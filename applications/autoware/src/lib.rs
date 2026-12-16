//! Localization pipeline of the Autoware port as one Awkernel DAG.
//!
//! ```text
//! start_dummy_data (50 ms)
//!   ├─ start_imu  → imu_driver → imu_corrector ─┐
//!   ├─ start_vel  → vehicle_velocity_converter ─┴→ gyro_odometer ─┐
//!   └─ start_pose → pose_dummy_generator ─────────────────────────┴→ ekf_localizer → ekf_sink
//! ```
//!
//! The IMU and the vehicle velocity are replayed from CSVs embedded at build time
//! (`IMU_CSV_PATH`, `VELOCITY_CSV_PATH`; see `build.rs`). Without them the source nodes
//! send fixed synthetic values. There is no NDT yet (#755), so `pose_dummy_generator` only
//! gives the EKF its initial pose; after that the EKF runs on the gyro odometer twist alone.
//! `ekf_sink` sends the odometry to the host over UDP (see [`odometry_udp`]).
//!
//! Each node owns its state inside its closure. The only static is the slot that hands the
//! newest odometry from `ekf_sink` to the UDP sender task (`odometry_udp`).

#![no_std]
extern crate alloc;

mod csv_input;
mod odometry_udp;

use alloc::{borrow::Cow, vec};
use awkernel_async_lib::dag::{create_dag, finish_create_dags};
use awkernel_async_lib::scheduler::SchedulerType;
use awkernel_lib::cpu::CpuSet;
use awkernel_lib::sync::mutex::{MCSNode, Mutex};
use common_types::transform::{Transform, TransformListener};
use common_types::{Header, Vector3};
use core::slice;
use core::sync::atomic::{AtomicBool, Ordering};
use core::time::Duration;
use ekf_localizer::{
    apply_twist_observability_gate, EKFModule, EKFOdometry, EKFParameters, Point3D, Pose,
    PoseWithCovariance, PoseWithCovarianceStamped, Quaternion,
};
use gyro_odometer::{GyroOdometerConfig, GyroOdometerCore};
use imu_corrector::{ImuCorrector, ImuWithCovariance};
use imu_driver::{build_imu_msg_from_csv_row, ImuMsg, TamagawaImuParser};
use vehicle_velocity_converter::{
    build_velocity_report_from_csv_row, Twist, TwistWithCovariance, TwistWithCovarianceStamped,
    VehicleVelocityConverter, VelocityReport,
};

const PERIOD_US: u64 = 50_000;
const PERIOD: Duration = Duration::from_micros(PERIOD_US);

const IMU_FRAME: &str = "imu_link";
const BASE_FRAME: &str = "base_link";
const MAP_FRAME: &str = "map";

/// Variance of each axis of the dummy initial pose. It has no sensor behind it.
const DUMMY_POSE_VARIANCE: f64 = 0.01;
/// Speed of the synthetic vehicle velocity used when no velocity CSV is embedded [m/s].
const SYNTHETIC_SPEED_MPS: f64 = 1.0;

/// Global EDF for every node and task of this application. The DAG sets the deadlines of
/// its nodes; the relative deadline here is what a standalone task gets [us].
fn sched() -> SchedulerType {
    SchedulerType::EDF(PERIOD_US, CpuSet::all())
}

pub async fn run() {
    awkernel_lib::delay::wait_microsec(1_000_000);

    log::info!("autoware: starting the localization DAG");

    odometry_udp::start().await;
    log::info!("autoware: waiting for the network stack");
    awkernel_async_lib::sleep(Duration::from_secs(2)).await;

    let dag = create_dag();

    dag.register_periodic_reactor::<_, (i32, i32, i32)>(
        "start_dummy_data".into(),
        || -> (i32, i32, i32) { (1, 2, 3) },
        vec![
            Cow::from("start_imu"),
            Cow::from("start_vel"),
            Cow::from("start_pose"),
        ],
        sched(),
        PERIOD,
        None,
    )
    .await;

    let imu_csv = csv_input::imu_replay();
    dag.register_reactor::<_, (i32,), (ImuMsg,)>(
        "imu_driver".into(),
        move |(_,): (i32,)| -> (ImuMsg,) {
            let now = uptime_ns();
            let imu = match imu_csv.next_row() {
                Some(row) => build_imu_msg_from_csv_row(&row, IMU_FRAME, now),
                None => synthetic_imu(now),
            };
            (imu,)
        },
        vec![Cow::from("start_imu")],
        vec![Cow::from("imu_data")],
        sched(),
        None,
    )
    .await;

    let velocity_csv = csv_input::velocity_replay();
    let converter = VehicleVelocityConverter::default();
    dag.register_reactor::<_, (i32,), (TwistWithCovarianceStamped,)>(
        "vehicle_velocity_converter".into(),
        move |(_,): (i32,)| -> (TwistWithCovarianceStamped,) {
            let now = uptime_ns();
            let report = match velocity_csv.next_row() {
                Some(row) => build_velocity_report_from_csv_row(&row, BASE_FRAME, now),
                None => synthetic_velocity_report(now),
            };
            (converter.convert_velocity_report(&report),)
        },
        vec![Cow::from("start_vel")],
        vec![Cow::from("velocity_twist")],
        sched(),
        None,
    )
    .await;

    // No mount transform is given, so the corrected IMU stays in `imu_link`; gyro_odometer
    // turns it into `base_link` with `StaticTransform`.
    let corrector = ImuCorrector::new();
    dag.register_reactor::<_, (ImuMsg,), (ImuWithCovariance,)>(
        "imu_corrector".into(),
        move |(imu,): (ImuMsg,)| -> (ImuWithCovariance,) {
            (corrector.correct_imu_with_covariance(&imu, None),)
        },
        vec![Cow::from("imu_data")],
        vec![Cow::from("corrected_imu_data")],
        sched(),
        None,
    )
    .await;

    match GyroOdometerCore::new(GyroOdometerConfig::default(), StaticTransform::imu_mount()) {
        Ok(core) => {
            let core = Mutex::new(core);
            dag.register_reactor::<_, (ImuWithCovariance, TwistWithCovarianceStamped), (
                Option<TwistWithCovarianceStamped>,
            )>(
                "gyro_odometer".into(),
                move |(imu, vehicle_twist): (ImuWithCovariance, TwistWithCovarianceStamped)|
                      -> (Option<TwistWithCovarianceStamped>,) {
                    let now = uptime_ns();
                    let mut node = MCSNode::new();
                    let mut core = core.lock(&mut node);
                    // Each call is one callback of the reference node. The vehicle twist
                    // is given first because the IMU goes through one more node. As in the
                    // reference, the twist callback fuses what is queued at that moment: the
                    // IMU of the previous tick. So tick k outputs (twist k, IMU k-1), the
                    // first tick outputs nothing, and a tick later than
                    // `message_timeout_sec` after the previous one outputs nothing either.
                    let after_twist = core.on_vehicle_twist(vehicle_twist, now);
                    let after_imu = core.on_imu(imu, now);
                    let twist = match (after_twist, after_imu) {
                        (_, Ok(output)) | (Ok(output), Err(_)) => {
                            Some(output.twist_with_covariance)
                        }
                        (Err(first), Err(second)) => {
                            log::debug!("gyro_odometer: no output ({first:?}, {second:?})");
                            None
                        }
                    };
                    (twist,)
                },
                vec![Cow::from("corrected_imu_data"), Cow::from("velocity_twist")],
                vec![Cow::from("twist_with_covariance")],
                sched(),
                None,
            )
            .await;
        }
        Err(e) => {
            log::error!("autoware: invalid gyro_odometer config: {e}");
            return;
        }
    }

    // Stand-in for NDT (#755): the initial pose once, nothing after that.
    let initial_pose_sent = AtomicBool::new(false);
    dag.register_reactor::<_, (i32,), (Option<PoseWithCovarianceStamped>,)>(
        "pose_dummy_generator".into(),
        move |(_,): (i32,)| -> (Option<PoseWithCovarianceStamped>,) {
            if initial_pose_sent.swap(true, Ordering::Relaxed) {
                return (None,);
            }
            (Some(dummy_initial_pose(uptime_ns())),)
        },
        vec![Cow::from("start_pose")],
        vec![Cow::from("dummy_pose")],
        sched(),
        None,
    )
    .await;

    let ekf = Mutex::new(EkfNode::new());
    dag.register_reactor::<_, (
        Option<PoseWithCovarianceStamped>,
        Option<TwistWithCovarianceStamped>,
    ), (Option<EKFOdometry>,)>(
        "ekf_localizer".into(),
        move |(pose, twist): (
            Option<PoseWithCovarianceStamped>,
            Option<TwistWithCovarianceStamped>,
        )|
              -> (Option<EKFOdometry>,) {
            let mut node = MCSNode::new();
            let mut ekf = ekf.lock(&mut node);
            (ekf.step(pose, twist, uptime_ns()),)
        },
        vec![Cow::from("dummy_pose"), Cow::from("twist_with_covariance")],
        vec![Cow::from("ekf_odometry")],
        sched(),
        None,
    )
    .await;

    dag.register_sink_reactor::<_, (Option<EKFOdometry>,)>(
        "ekf_sink".into(),
        |(odometry,): (Option<EKFOdometry>,)| {
            if let Some(odometry) = odometry {
                odometry_udp::publish(&odometry);
            }
        },
        vec![Cow::from("ekf_odometry")],
        sched(),
        PERIOD,
        None,
    )
    .await;

    match finish_create_dags(slice::from_ref(&dag)).await {
        Ok(()) => log::info!("autoware: DAG created"),
        Err(errors) => {
            log::error!("autoware: failed to create the DAG");
            for error in errors {
                log::error!("- {error}");
            }
        }
    }
}

/// The EKF and the time of its last prediction.
struct EkfNode {
    ekf: EKFModule,
    params: EKFParameters,
    initialized: bool,
    last_predict_ns: Option<u64>,
}

impl EkfNode {
    fn new() -> Self {
        let params = EKFParameters::default();
        Self {
            ekf: EKFModule::new(params.clone()),
            params,
            initialized: false,
            last_predict_ns: None,
        }
    }

    /// One tick: predict, then fuse whatever arrived. `None` until the first pose.
    fn step(
        &mut self,
        pose: Option<PoseWithCovarianceStamped>,
        twist: Option<TwistWithCovarianceStamped>,
        now: u64,
    ) -> Option<EKFOdometry> {
        let pose = if self.initialized {
            pose
        } else {
            // The reference initializes from `initialpose` and fuses later poses only.
            // No TF is wired in, and the pose is already in `map`, so the transform is
            // the identity.
            let initial = pose?;
            self.ekf.initialize(&initial, &Transform::identity());
            self.initialized = true;
            None
        };

        let dt = self.elapsed_sec(now);
        // `predict_with_delay` does not age the delay buffer itself.
        self.ekf.accumulate_delay_time(dt);
        self.ekf.predict_with_delay(dt);

        if let Some(pose) = pose {
            if !self.ekf.measurement_update_pose(&pose, now) {
                log::debug!("ekf_localizer: pose rejected");
            }
        }
        if let Some(mut twist) = twist {
            apply_twist_observability_gate(
                &mut twist,
                self.params.threshold_observable_velocity_mps,
            );
            if !self.ekf.measurement_update_twist(&twist, now) {
                log::debug!("ekf_localizer: twist rejected");
            }
        }

        Some(self.odometry(now))
    }

    /// Seconds since the last prediction; one period on the first one.
    fn elapsed_sec(&mut self, now: u64) -> f64 {
        let previous = self.last_predict_ns.replace(now);
        match previous {
            Some(previous) => Duration::from_nanos(now.saturating_sub(previous)).as_secs_f64(),
            None => PERIOD.as_secs_f64(),
        }
    }

    fn odometry(&self, now: u64) -> EKFOdometry {
        let pose = self.ekf.get_current_pose(false, now);
        let twist = self.ekf.get_current_twist(now);
        EKFOdometry {
            header: Header {
                frame_id: MAP_FRAME,
                timestamp: now,
            },
            child_frame_id: BASE_FRAME,
            pose: PoseWithCovariance {
                pose: pose.pose,
                covariance: self.ekf.get_current_pose_covariance(),
            },
            twist: TwistWithCovariance {
                twist: Twist {
                    linear: Vector3::new(
                        twist.twist.linear.x,
                        twist.twist.linear.y,
                        twist.twist.linear.z,
                    ),
                    angular: Vector3::new(
                        twist.twist.angular.x,
                        twist.twist.angular.y,
                        twist.twist.angular.z,
                    ),
                },
                covariance: self.ekf.get_current_twist_covariance(),
            },
        }
    }
}

/// A single fixed transform. Stands in for TF until a TF tree exists.
struct StaticTransform {
    from: &'static str,
    to: &'static str,
    transform: Transform,
}

impl StaticTransform {
    /// `imu_link` → `base_link`. The sample CSVs do not say how the IMU is mounted, so
    /// this assumes it is aligned with `base_link` (as #690 did).
    fn imu_mount() -> Self {
        Self {
            from: IMU_FRAME,
            to: BASE_FRAME,
            transform: Transform::identity(),
        }
    }
}

impl TransformListener for StaticTransform {
    fn get_latest_transform(&self, from_frame: &str, to_frame: &str) -> Option<Transform> {
        (from_frame == self.from && to_frame == self.to).then(|| self.transform.clone())
    }

    fn get_transform_at_time(
        &self,
        from_frame: &str,
        to_frame: &str,
        _timestamp: u64,
    ) -> Option<Transform> {
        self.get_latest_transform(from_frame, to_frame)
    }
}

fn synthetic_imu(now: u64) -> ImuMsg {
    let mut parser = TamagawaImuParser::new(IMU_FRAME);
    let data = parser.generate_static_dummy_data(now);
    parser.parse_binary_data(&data, now).unwrap_or_default()
}

fn synthetic_velocity_report(now: u64) -> VelocityReport {
    VelocityReport {
        header: Header {
            frame_id: BASE_FRAME,
            timestamp: now,
        },
        longitudinal_velocity: SYNTHETIC_SPEED_MPS,
        lateral_velocity: 0.0,
        heading_rate: 0.0,
    }
}

fn dummy_initial_pose(now: u64) -> PoseWithCovarianceStamped {
    let mut covariance = [0.0; 36];
    for i in 0..6 {
        if let Some(c) = covariance.get_mut(i * 7) {
            *c = DUMMY_POSE_VARIANCE;
        }
    }
    PoseWithCovarianceStamped {
        header: Header {
            frame_id: MAP_FRAME,
            timestamp: now,
        },
        pose: PoseWithCovariance {
            pose: Pose {
                position: Point3D {
                    x: 0.0,
                    y: 0.0,
                    z: 0.0,
                },
                orientation: Quaternion {
                    x: 0.0,
                    y: 0.0,
                    z: 0.0,
                    w: 1.0,
                },
            },
            covariance,
        },
    }
}

/// Awkernel uptime [ns], saturated to `u64`.
fn uptime_ns() -> u64 {
    u64::try_from(awkernel_lib::delay::uptime_nano()).unwrap_or(u64::MAX)
}
