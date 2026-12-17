// Copyright 2015-2019 Autoware Foundation
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.
//
// Ported from the following versions of the original C++ code:
// core/autoware_core:
// type: git
// url: https://github.com/autowarefoundation/autoware_core.git
// original file path: localization/autoware_gyro_odometer/src/gyro_odometer_core.cpp
// test code: localization/autoware_gyro_odometer/test/test_gyro_odometer_helper.cpp
// version: 1.8.0

//! Gyro odometer: fuses the vehicle's longitudinal velocity with the IMU's angular velocity
//! into one twist with covariance for the EKF.
//!
//! # Reference behavior (autoware_core 1.8.0)
//!
//! [`GyroOdometerCore::on_vehicle_twist`] and [`GyroOdometerCore::on_imu`] correspond to the
//! reference node's two subscription callbacks: each one stores the message and immediately
//! runs [`GyroOdometerCore::concat_gyro_and_odometer`], which decides whether a twist is
//! produced. The checks run in the reference's order:
//!
//! 1. Until both a vehicle twist and an IMU message have arrived once, both queues are cleared
//!    and nothing is produced ([`NoOutput::VehicleTwistNotArrived`],
//!    [`NoOutput::ImuNotArrived`]).
//! 2. If the stamp of the most recently received vehicle twist or IMU message is more than
//!    `message_timeout_sec` away from `now` (in either direction), both queues are cleared and
//!    nothing is produced ([`NoOutput::VehicleTwistTimeout`], [`NoOutput::ImuTimeout`]).
//! 3. If either queue is empty, nothing is produced and the queues are kept, so the next
//!    message can complete the pair ([`NoOutput::VehicleTwistQueueEmpty`],
//!    [`NoOutput::ImuQueueEmpty`]).
//! 4. The transform from the frame of the oldest queued IMU message to `output_frame` is looked
//!    up. If it is unavailable, both queues are cleared and nothing is produced
//!    ([`NoOutput::TransformUnavailable`]). A frame equal to `output_frame` needs no lookup
//!    (identity), as with tf2.
//! 5. Every queued angular velocity is rotated into `output_frame`, and every angular velocity
//!    covariance is replaced by [`transform_covariance`]: the maximum of its three variances on
//!    all three diagonal entries, off-diagonals cleared. This is not a covariance rotation;
//!    diag(1, 2, 3) becomes diag(3, 3, 3) even for an identity transform.
//! 6. The output is the mean of all queued vehicle `linear.x` and all queued angular
//!    velocities. Each covariance is the mean of the queued variances divided again by the
//!    number of samples. The Y and Z linear variances are 100000. The stamp is the later of the
//!    newest queued vehicle twist and the newest queued IMU message, and the frame is
//!    `output_frame`. Both queues are then cleared.
//!
//! [`GyroOdometerOutput::twist_with_covariance_raw`] is the reference's
//! `twist_with_covariance_raw` topic. [`GyroOdometerOutput::twist_with_covariance`] is its
//! `twist_with_covariance` topic: the same message with the angular velocity zeroed when the
//! vehicle is stopped (`|angular.z| < 0.01` and `|linear.x| < 0.01`). The reference's
//! `TwistStamped` topics carry the same values without covariance and are not produced here.
//!
//! # Deliberate differences from the reference
//!
//! - **No output is a value, not silence.** The reference just does not publish. Here every
//!   call returns either a [`GyroOdometerOutput`] or the [`NoOutput`] reason, so a caller (for
//!   example a DAG reactor) can decide how to propagate "no output" and tests can compare
//!   whether an output is produced.
//! - **Bounded queues.** The reference queues are unbounded (in practice they are emptied by
//!   every output and by the timeout check). Here each queue holds at most
//!   [`GyroOdometerConfig::queue_size`] messages, allocated up front. When a queue is full the
//!   oldest message is dropped and counted ([`GyroOdometerCore::dropped_vehicle_twists`],
//!   [`GyroOdometerCore::dropped_imus`]), so the output averages the newest `queue_size`
//!   samples. With the default size this does not happen unless one input arrives more than
//!   100 times while the other queue stays empty and neither times out.
//! - **Transforms come from a [`TransformListener`]** given at construction (for example a
//!   static IMU mounting transform) instead of the ROS TF tree.
//! - **The IMU is rotated into `output_frame`, not out of it.** Here
//!   `get_latest_transform(imu_frame, output_frame)` is the transform that maps vectors in
//!   `imu_frame` into `output_frame` (the convention `imu_corrector` already uses), and it is
//!   applied to the angular velocity. The reference makes the same call, but
//!   `autoware_utils_tf::TransformListener::get_latest_transform(from, to)` forwards it
//!   unchanged to tf2 `lookupTransform(target_frame, source_frame)`, so `imu_frame` becomes the
//!   target: the reference applies the `output_frame` → `imu_frame` transform, the inverse of
//!   the IMU mounting rotation, to IMU vectors. Both agree when the rotation is its own inverse
//!   (identity, 180° about any axis) and, for `angular.z` only, when it is about z alone (yaw).
//!   They differ otherwise: with `base_link` → `imu_link` rolled +90° and an angular velocity
//!   of (0.1, 0.2, 0.3) rad/s, this port gives `angular.z` = +0.2 and the reference −0.2.
//!   This port keeps the physical rotation because `angular.z` is the yaw rate the EKF
//!   integrates, and the inverse puts the roll and pitch rates into it with the wrong sign
//!   whenever the IMU is tilted.
//! - **No diagnostics topic.** The reasons the reference reports through diagnostics are the
//!   [`NoOutput`] variants.
//!
//! # Out-of-order input
//!
//! As in the reference, messages are used in arrival order, whatever their stamps: an older
//! stamp arriving later becomes the "latest" stamp for the timeout check, and the output
//! stamp is taken from the newest *queued* message of each kind, so it can go backwards when
//! inputs arrive out of order.

#![no_std]
extern crate alloc;

use alloc::collections::VecDeque;
use core::time::Duration;

pub use common_types::{
    transform::{Transform, TransformListener},
    Header, Vector3,
};
pub use imu_corrector::{transform_covariance, ImuWithCovariance};
pub use imu_driver::ImuMsg;
pub use vehicle_velocity_converter::{Twist, TwistWithCovariance, TwistWithCovarianceStamped};

const COV_IDX_X_X: usize = 0;
const COV_IDX_Y_Y: usize = 4;
const COV_IDX_Z_Z: usize = 8;
const COV_IDX_XYZRPY_X_X: usize = 0;
const COV_IDX_XYZRPY_Y_Y: usize = 7;
const COV_IDX_XYZRPY_Z_Z: usize = 14;
const COV_IDX_XYZRPY_ROLL_ROLL: usize = 21;
const COV_IDX_XYZRPY_PITCH_PITCH: usize = 28;
const COV_IDX_XYZRPY_YAW_YAW: usize = 35;

/// Variance the reference assigns to the unobserved Y and Z linear velocities.
const UNOBSERVED_LINEAR_VARIANCE: f64 = 100000.0;
/// Below both of these (|angular.z| [rad/s] and |linear.x| [m/s]) the vehicle is treated as
/// stopped and the IMU yaw bias is cleared (reference `publish_data`).
const STOP_ANGULAR_VELOCITY_THRESHOLD: f64 = 0.01;
const STOP_LINEAR_VELOCITY_THRESHOLD: f64 = 0.01;

/// Parameters of the gyro odometer. The defaults are the reference's
/// `config/gyro_odometer.param.yaml` (1.8.0) plus the queue bound this port adds.
#[derive(Debug, Clone)]
pub struct GyroOdometerConfig {
    /// Frame of the output twist. Angular velocities are transformed into it.
    pub output_frame: &'static str,
    /// Maximum distance \[s\] between `now` and the latest received stamp of each input.
    pub message_timeout_sec: f64,
    /// Maximum number of messages kept in each input queue (not in the reference).
    pub queue_size: usize,
}

impl Default for GyroOdometerConfig {
    fn default() -> Self {
        Self {
            output_frame: "base_link",
            message_timeout_sec: 0.2,
            queue_size: 100,
        }
    }
}

/// Why a configuration was rejected by [`GyroOdometerCore::new`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConfigError {
    EmptyOutputFrame,
    /// `message_timeout_sec` is NaN or negative.
    InvalidMessageTimeout,
    ZeroQueueSize,
}

impl core::fmt::Display for ConfigError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ConfigError::EmptyOutputFrame => write!(f, "output_frame is empty"),
            ConfigError::InvalidMessageTimeout => {
                write!(f, "message_timeout_sec must be a non-negative number")
            }
            ConfigError::ZeroQueueSize => write!(f, "queue_size must be at least 1"),
        }
    }
}

impl core::error::Error for ConfigError {}

/// Why a call produced no twist. Each variant is one early return of the reference's
/// `concat_gyro_and_odometer()`, in the order they are checked.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum NoOutput {
    /// No vehicle twist has arrived yet. Both queues were cleared.
    VehicleTwistNotArrived,
    /// No IMU message has arrived yet. Both queues were cleared.
    ImuNotArrived,
    /// The latest vehicle twist stamp is `dt_sec` away from `now`. Both queues were cleared.
    VehicleTwistTimeout { dt_sec: f64 },
    /// The latest IMU stamp is `dt_sec` away from `now`. Both queues were cleared.
    ImuTimeout { dt_sec: f64 },
    /// The vehicle twist queue is empty. The queues were kept.
    VehicleTwistQueueEmpty,
    /// The IMU queue is empty. The queues were kept.
    ImuQueueEmpty,
    /// No transform from the IMU frame to `output_frame`. Both queues were cleared.
    TransformUnavailable,
}

/// The two twist-with-covariance topics of the reference node for one fused output.
#[derive(Debug, Clone)]
pub struct GyroOdometerOutput {
    /// `twist_with_covariance_raw`: the fused twist as computed.
    pub twist_with_covariance_raw: TwistWithCovarianceStamped,
    /// `twist_with_covariance`: the fused twist with the angular velocity zeroed when the
    /// vehicle is stopped. This is the one the EKF consumes.
    pub twist_with_covariance: TwistWithCovarianceStamped,
}

pub type ConcatResult = core::result::Result<GyroOdometerOutput, NoOutput>;

/// The gyro odometer state. The caller owns it (one instance per node).
pub struct GyroOdometerCore<T: TransformListener> {
    config: GyroOdometerConfig,
    transform_listener: T,
    vehicle_twist_arrived: bool,
    imu_arrived: bool,
    latest_vehicle_twist_stamp: u64,
    latest_imu_stamp: u64,
    vehicle_twist_queue: VecDeque<TwistWithCovarianceStamped>,
    gyro_queue: VecDeque<ImuWithCovariance>,
    dropped_vehicle_twists: u64,
    dropped_imus: u64,
}

impl<T: TransformListener> GyroOdometerCore<T> {
    /// Creates a gyro odometer. Both queues are allocated here with `config.queue_size`
    /// entries, so receiving messages does not allocate.
    pub fn new(
        config: GyroOdometerConfig,
        transform_listener: T,
    ) -> core::result::Result<Self, ConfigError> {
        if config.output_frame.is_empty() {
            return Err(ConfigError::EmptyOutputFrame);
        }
        // An infinite timeout is accepted and disables the check.
        if config.message_timeout_sec.is_nan() || config.message_timeout_sec < 0.0 {
            return Err(ConfigError::InvalidMessageTimeout);
        }
        if config.queue_size == 0 {
            return Err(ConfigError::ZeroQueueSize);
        }

        let queue_size = config.queue_size;
        Ok(Self {
            config,
            transform_listener,
            vehicle_twist_arrived: false,
            imu_arrived: false,
            latest_vehicle_twist_stamp: 0,
            latest_imu_stamp: 0,
            vehicle_twist_queue: VecDeque::with_capacity(queue_size),
            gyro_queue: VecDeque::with_capacity(queue_size),
            dropped_vehicle_twists: 0,
            dropped_imus: 0,
        })
    }

    pub fn config(&self) -> &GyroOdometerConfig {
        &self.config
    }

    /// Reference `callback_vehicle_twist`: stores the message and runs
    /// [`Self::concat_gyro_and_odometer`] at `now` [ns, same clock as the message stamps].
    pub fn on_vehicle_twist(
        &mut self,
        vehicle_twist: TwistWithCovarianceStamped,
        now: u64,
    ) -> ConcatResult {
        self.vehicle_twist_arrived = true;
        self.latest_vehicle_twist_stamp = vehicle_twist.header.timestamp;
        if push_bounded(
            &mut self.vehicle_twist_queue,
            vehicle_twist,
            self.config.queue_size,
        ) {
            self.dropped_vehicle_twists = self.dropped_vehicle_twists.saturating_add(1);
        }
        self.concat_gyro_and_odometer(now)
    }

    /// Reference `callback_imu`: stores the message and runs
    /// [`Self::concat_gyro_and_odometer`] at `now` [ns, same clock as the message stamps].
    pub fn on_imu(&mut self, imu: ImuWithCovariance, now: u64) -> ConcatResult {
        self.imu_arrived = true;
        self.latest_imu_stamp = imu.header.timestamp;
        if push_bounded(&mut self.gyro_queue, imu, self.config.queue_size) {
            self.dropped_imus = self.dropped_imus.saturating_add(1);
        }
        self.concat_gyro_and_odometer(now)
    }

    /// Reference `concat_gyro_and_odometer()`, see the crate documentation for the steps.
    pub fn concat_gyro_and_odometer(&mut self, now: u64) -> ConcatResult {
        if !self.vehicle_twist_arrived {
            self.clear_queues();
            return Err(NoOutput::VehicleTwistNotArrived);
        }
        if !self.imu_arrived {
            self.clear_queues();
            return Err(NoOutput::ImuNotArrived);
        }

        let vehicle_twist_dt_sec = elapsed_sec(now, self.latest_vehicle_twist_stamp);
        let imu_dt_sec = elapsed_sec(now, self.latest_imu_stamp);
        if vehicle_twist_dt_sec > self.config.message_timeout_sec {
            self.clear_queues();
            return Err(NoOutput::VehicleTwistTimeout {
                dt_sec: vehicle_twist_dt_sec,
            });
        }
        if imu_dt_sec > self.config.message_timeout_sec {
            self.clear_queues();
            return Err(NoOutput::ImuTimeout { dt_sec: imu_dt_sec });
        }

        let Some(imu_frame) = self.gyro_queue.front().map(|imu| imu.header.frame_id) else {
            return if self.vehicle_twist_queue.is_empty() {
                Err(NoOutput::VehicleTwistQueueEmpty)
            } else {
                Err(NoOutput::ImuQueueEmpty)
            };
        };
        if self.vehicle_twist_queue.is_empty() {
            return Err(NoOutput::VehicleTwistQueueEmpty);
        }

        let Some(tf) = self.lookup_transform(imu_frame) else {
            self.clear_queues();
            return Err(NoOutput::TransformUnavailable);
        };

        for gyro in &mut self.gyro_queue {
            gyro.header.frame_id = self.config.output_frame;
            gyro.angular_velocity = tf.rotate(&gyro.angular_velocity);
            gyro.angular_velocity_covariance =
                transform_covariance(&gyro.angular_velocity_covariance);
        }

        let raw = fuse(
            &self.vehicle_twist_queue,
            &self.gyro_queue,
            self.config.output_frame,
        );
        self.clear_queues();

        let raw = raw.ok_or(NoOutput::VehicleTwistQueueEmpty)?;
        let compensated = apply_stop_compensation(&raw);
        Ok(GyroOdometerOutput {
            twist_with_covariance_raw: raw,
            twist_with_covariance: compensated,
        })
    }

    /// Number of (vehicle twist, IMU) messages currently queued.
    pub fn queue_sizes(&self) -> (usize, usize) {
        (self.vehicle_twist_queue.len(), self.gyro_queue.len())
    }

    /// Vehicle twists dropped because their queue was full.
    pub fn dropped_vehicle_twists(&self) -> u64 {
        self.dropped_vehicle_twists
    }

    /// IMU messages dropped because their queue was full.
    pub fn dropped_imus(&self) -> u64 {
        self.dropped_imus
    }

    fn lookup_transform(&self, from_frame: &str) -> Option<Transform> {
        if from_frame == self.config.output_frame {
            return Some(Transform::identity());
        }
        self.transform_listener
            .get_latest_transform(from_frame, self.config.output_frame)
    }

    fn clear_queues(&mut self) {
        self.vehicle_twist_queue.clear();
        self.gyro_queue.clear();
    }
}

/// Pushes `item`, dropping the oldest entry first when `queue` already holds `capacity`
/// entries. Returns whether an entry was dropped.
fn push_bounded<M>(queue: &mut VecDeque<M>, item: M, capacity: usize) -> bool {
    let dropped = queue.len() >= capacity && queue.pop_front().is_some();
    queue.push_back(item);
    dropped
}

/// `|now - stamp|` in seconds; both are nanoseconds on the same clock.
fn elapsed_sec(now: u64, stamp: u64) -> f64 {
    Duration::from_nanos(now.abs_diff(stamp)).as_secs_f64()
}

/// Reference fusion step (means and covariances of both queues). Returns `None` if either
/// queue is empty.
fn fuse(
    vehicle_twist_queue: &VecDeque<TwistWithCovarianceStamped>,
    gyro_queue: &VecDeque<ImuWithCovariance>,
    output_frame: &'static str,
) -> Option<TwistWithCovarianceStamped> {
    let latest_vehicle_twist_stamp = vehicle_twist_queue.back()?.header.timestamp;
    let latest_imu_stamp = gyro_queue.back()?.header.timestamp;

    let mut vehicle_count = 0.0;
    let mut vx_mean = 0.0;
    let mut vx_covariance = 0.0;
    for vehicle_twist in vehicle_twist_queue {
        vehicle_count += 1.0;
        vx_mean += vehicle_twist.twist.twist.linear.x;
        vx_covariance += vehicle_twist.twist.covariance[COV_IDX_XYZRPY_X_X];
    }
    vx_mean /= vehicle_count;
    vx_covariance /= vehicle_count;

    let mut gyro_count = 0.0;
    let mut gyro_mean = Vector3::new(0.0, 0.0, 0.0);
    let mut gyro_covariance = Vector3::new(0.0, 0.0, 0.0);
    for gyro in gyro_queue {
        gyro_count += 1.0;
        gyro_mean += gyro.angular_velocity;
        gyro_covariance.x += gyro.angular_velocity_covariance[COV_IDX_X_X];
        gyro_covariance.y += gyro.angular_velocity_covariance[COV_IDX_Y_Y];
        gyro_covariance.z += gyro.angular_velocity_covariance[COV_IDX_Z_Z];
    }
    gyro_mean /= gyro_count;
    gyro_covariance /= gyro_count;

    let mut covariance = [0.0; 36];
    // As in the reference, the mean variance is divided again by the number of samples.
    covariance[COV_IDX_XYZRPY_X_X] = vx_covariance / vehicle_count;
    covariance[COV_IDX_XYZRPY_Y_Y] = UNOBSERVED_LINEAR_VARIANCE;
    covariance[COV_IDX_XYZRPY_Z_Z] = UNOBSERVED_LINEAR_VARIANCE;
    covariance[COV_IDX_XYZRPY_ROLL_ROLL] = gyro_covariance.x / gyro_count;
    covariance[COV_IDX_XYZRPY_PITCH_PITCH] = gyro_covariance.y / gyro_count;
    covariance[COV_IDX_XYZRPY_YAW_YAW] = gyro_covariance.z / gyro_count;

    Some(TwistWithCovarianceStamped {
        header: Header {
            frame_id: output_frame,
            timestamp: latest_vehicle_twist_stamp.max(latest_imu_stamp),
        },
        twist: TwistWithCovariance {
            twist: Twist {
                linear: Vector3::new(vx_mean, 0.0, 0.0),
                angular: gyro_mean,
            },
            covariance,
        },
    })
}

/// Reference `publish_data`: clears the IMU yaw bias when the vehicle is stopped by zeroing
/// the angular velocity. The covariance is unchanged.
pub fn apply_stop_compensation(
    twist_with_cov_raw: &TwistWithCovarianceStamped,
) -> TwistWithCovarianceStamped {
    let mut twist = twist_with_cov_raw.clone();
    if twist.twist.twist.angular.z.abs() < STOP_ANGULAR_VELOCITY_THRESHOLD
        && twist.twist.twist.linear.x.abs() < STOP_LINEAR_VELOCITY_THRESHOLD
    {
        twist.twist.twist.angular = Vector3::new(0.0, 0.0, 0.0);
    }
    twist
}

#[cfg(test)]
mod tests {
    use super::*;
    use common_types::transform::MockTransformListener;
    use common_types::Quaternion;

    const T0: u64 = 1_000_000_000;
    const MS: u64 = 1_000_000;

    fn assert_close(actual: f64, expected: f64) {
        assert!(
            (actual - expected).abs() < 1e-12,
            "actual {actual}, expected {expected}"
        );
    }

    // Equivalent helpers to Autoware C++ test helper.
    fn generate_sample_imu() -> ImuMsg {
        ImuMsg {
            header: Header {
                frame_id: "base_link",
                timestamp: 123456789,
            },
            angular_velocity: Vector3::new(0.1, 0.2, 0.3),
            linear_acceleration: Vector3::new(9.8, 0.0, 0.0),
        }
    }

    fn generate_sample_velocity() -> TwistWithCovarianceStamped {
        TwistWithCovarianceStamped {
            header: Header {
                frame_id: "base_link",
                timestamp: 123456789,
            },
            twist: TwistWithCovariance {
                twist: Twist {
                    linear: Vector3::new(1.0, 0.0, 0.0),
                    angular: Vector3::new(0.0, 0.0, 0.0),
                },
                covariance: [0.0; 36],
            },
        }
    }

    fn imu_at(
        frame_id: &'static str,
        timestamp: u64,
        angular_velocity: Vector3<f64>,
        covariance_diag: [f64; 3],
    ) -> ImuWithCovariance {
        let mut imu = ImuWithCovariance::from_imu_msg(&generate_sample_imu());
        imu.header = Header {
            frame_id,
            timestamp,
        };
        imu.angular_velocity = angular_velocity;
        imu.angular_velocity_covariance = [
            covariance_diag[0],
            0.0,
            0.0,
            0.0,
            covariance_diag[1],
            0.0,
            0.0,
            0.0,
            covariance_diag[2],
        ];
        imu
    }

    fn base_link_imu(timestamp: u64, covariance_diag: [f64; 3]) -> ImuWithCovariance {
        imu_at(
            "base_link",
            timestamp,
            Vector3::new(0.1, 0.2, 0.3),
            covariance_diag,
        )
    }

    fn vehicle_twist_at(timestamp: u64, vx: f64, vx_variance: f64) -> TwistWithCovarianceStamped {
        let mut twist = generate_sample_velocity();
        twist.header.timestamp = timestamp;
        twist.twist.twist.linear.x = vx;
        twist.twist.covariance[COV_IDX_XYZRPY_X_X] = vx_variance;
        twist
    }

    fn core_with(
        config: GyroOdometerConfig,
        listener: MockTransformListener,
    ) -> GyroOdometerCore<MockTransformListener> {
        GyroOdometerCore::new(config, listener).expect("valid config")
    }

    fn default_core() -> GyroOdometerCore<MockTransformListener> {
        core_with(GyroOdometerConfig::default(), MockTransformListener::new())
    }

    /// Brings a core past the "first arrival" checks with both queues empty: the first IMU is
    /// cleared by `VehicleTwistNotArrived`, the first twist then finds the IMU queue empty.
    fn arrived_core(now: u64) -> GyroOdometerCore<MockTransformListener> {
        let mut core = default_core();
        assert_eq!(
            core.on_imu(base_link_imu(now, [0.0; 3]), now).unwrap_err(),
            NoOutput::VehicleTwistNotArrived
        );
        assert_eq!(
            core.on_vehicle_twist(vehicle_twist_at(now, 1.0, 0.0), now)
                .unwrap_err(),
            NoOutput::ImuQueueEmpty
        );
        assert_eq!(core.queue_sizes(), (1, 0));
        core
    }

    fn angular_covariance(twist: &TwistWithCovarianceStamped) -> [f64; 3] {
        [
            twist.twist.covariance[COV_IDX_XYZRPY_ROLL_ROLL],
            twist.twist.covariance[COV_IDX_XYZRPY_PITCH_PITCH],
            twist.twist.covariance[COV_IDX_XYZRPY_YAW_YAW],
        ]
    }

    fn yaw_90_degrees() -> Transform {
        let c = core::f64::consts::FRAC_1_SQRT_2;
        Transform::try_new(Vector3::zeros(), Quaternion::new(c, 0.0, 0.0, c)).unwrap()
    }

    // --- configuration -------------------------------------------------------------------

    #[test]
    fn default_config_matches_reference_param_yaml() {
        let config = GyroOdometerConfig::default();
        assert_eq!(config.output_frame, "base_link");
        assert_close(config.message_timeout_sec, 0.2);
    }

    #[test]
    fn new_rejects_invalid_config() {
        let reject = |config: GyroOdometerConfig| {
            GyroOdometerCore::new(config, MockTransformListener::new()).err()
        };
        assert_eq!(
            reject(GyroOdometerConfig {
                output_frame: "",
                ..GyroOdometerConfig::default()
            }),
            Some(ConfigError::EmptyOutputFrame)
        );
        for timeout in [f64::NAN, -0.1] {
            assert_eq!(
                reject(GyroOdometerConfig {
                    message_timeout_sec: timeout,
                    ..GyroOdometerConfig::default()
                }),
                Some(ConfigError::InvalidMessageTimeout)
            );
        }
        assert_eq!(
            reject(GyroOdometerConfig {
                queue_size: 0,
                ..GyroOdometerConfig::default()
            }),
            Some(ConfigError::ZeroQueueSize)
        );
    }

    #[test]
    fn test_imu_with_covariance_conversion() {
        let imu_msg = generate_sample_imu();

        let imu_with_cov = ImuWithCovariance::from_imu_msg(&imu_msg);
        let converted_back = imu_with_cov.to_imu_msg();

        assert_eq!(imu_msg.header.frame_id, converted_back.header.frame_id);
        assert_eq!(imu_msg.header.timestamp, converted_back.header.timestamp);
        assert_eq!(imu_msg.angular_velocity, converted_back.angular_velocity);
    }

    #[test]
    fn test_transform_covariance_from_imu_corrector() {
        let input = [1.0, 0.0, 0.0, 0.0, 2.0, 0.0, 0.0, 0.0, 3.0];
        let output = transform_covariance(&input);
        assert_eq!(output[COV_IDX_X_X], 3.0);
        assert_eq!(output[COV_IDX_Y_Y], 3.0);
        assert_eq!(output[COV_IDX_Z_Z], 3.0);
    }

    // --- output trigger (reference callback / concat semantics) --------------------------

    // Reference test_gyro_odometer_pubsub.cpp TestGyroOdometerWithImuAndVelocity: with both
    // inputs published (twice each), a twist is produced.
    #[test]
    fn produces_twist_once_both_inputs_are_queued() {
        let mut core = arrived_core(T0);
        let output = core
            .on_imu(base_link_imu(T0 + MS, [0.0; 3]), T0 + MS)
            .expect("both queues hold one message");
        let twist = &output.twist_with_covariance_raw;
        assert_close(twist.twist.twist.linear.x, 1.0);
        assert_eq!(twist.twist.twist.angular, Vector3::new(0.1, 0.2, 0.3));
        assert_eq!(core.queue_sizes(), (0, 0));
    }

    // Reference TestGyroOdometerImuOnly: IMU alone never produces a twist, and every call
    // clears the queues because no vehicle twist has arrived.
    #[test]
    fn imu_only_produces_nothing() {
        let mut core = default_core();
        for i in 0..3 {
            let now = T0 + i * MS;
            assert_eq!(
                core.on_imu(base_link_imu(now, [0.0; 3]), now).unwrap_err(),
                NoOutput::VehicleTwistNotArrived
            );
            assert_eq!(core.queue_sizes(), (0, 0));
        }
    }

    #[test]
    fn vehicle_twist_only_produces_nothing() {
        let mut core = default_core();
        assert_eq!(
            core.on_vehicle_twist(vehicle_twist_at(T0, 1.0, 0.0), T0)
                .unwrap_err(),
            NoOutput::ImuNotArrived
        );
        assert_eq!(core.queue_sizes(), (0, 0));
    }

    // When one queue is empty the reference keeps the other queue and waits.
    #[test]
    fn waits_with_queues_kept_when_one_queue_is_empty() {
        let mut core = arrived_core(T0);
        core.on_imu(base_link_imu(T0 + MS, [0.0; 3]), T0 + MS)
            .expect("pair completed");

        assert_eq!(
            core.on_imu(base_link_imu(T0 + 2 * MS, [0.0; 3]), T0 + 2 * MS)
                .unwrap_err(),
            NoOutput::VehicleTwistQueueEmpty
        );
        assert_eq!(core.queue_sizes(), (0, 1));
    }

    // Different input rates: IMU messages that arrive between two vehicle twists are averaged
    // into the next output, and their variances are divided by the sample count again.
    #[test]
    fn averages_all_queued_imu_messages_between_vehicle_twists() {
        let mut core = arrived_core(T0);
        core.on_imu(base_link_imu(T0 + MS, [0.0; 3]), T0 + MS)
            .expect("pair completed");

        let a = imu_at(
            "base_link",
            T0 + 2 * MS,
            Vector3::new(0.0, 0.0, 0.2),
            [0.4, 0.4, 0.4],
        );
        let b = imu_at(
            "base_link",
            T0 + 3 * MS,
            Vector3::new(0.0, 0.0, 0.4),
            [0.8, 0.8, 0.8],
        );
        assert!(core.on_imu(a, T0 + 2 * MS).is_err());
        assert!(core.on_imu(b, T0 + 3 * MS).is_err());

        let output = core
            .on_vehicle_twist(vehicle_twist_at(T0 + 4 * MS, 2.0, 0.5), T0 + 4 * MS)
            .expect("pair completed");
        let twist = &output.twist_with_covariance_raw;
        assert_close(twist.twist.twist.linear.x, 2.0);
        assert_close(twist.twist.twist.angular.z, 0.3);
        // vx: mean 0.5 over one sample -> 0.5; gyro: mean 0.6 over two samples -> 0.3.
        assert_close(twist.twist.covariance[COV_IDX_XYZRPY_X_X], 0.5);
        for variance in angular_covariance(twist) {
            assert_close(variance, 0.3);
        }
        assert_close(twist.twist.covariance[COV_IDX_XYZRPY_Y_Y], 100000.0);
        assert_close(twist.twist.covariance[COV_IDX_XYZRPY_Z_Z], 100000.0);
    }

    // The output stamp is the later of the newest queued twist and the newest queued IMU.
    #[test]
    fn output_stamp_is_the_later_of_the_newest_inputs() {
        let mut core = arrived_core(T0);
        let output = core
            .on_imu(base_link_imu(T0 + 5 * MS, [0.0; 3]), T0 + 5 * MS)
            .expect("pair completed");
        assert_eq!(
            output.twist_with_covariance_raw.header.timestamp,
            T0 + 5 * MS
        );

        assert!(core
            .on_imu(base_link_imu(T0 + 6 * MS, [0.0; 3]), T0 + 9 * MS)
            .is_err());
        let output = core
            .on_vehicle_twist(vehicle_twist_at(T0 + 8 * MS, 1.0, 0.0), T0 + 9 * MS)
            .expect("pair completed");
        assert_eq!(
            output.twist_with_covariance_raw.header.timestamp,
            T0 + 8 * MS
        );
    }

    // --- covariance (issue: diag(1, 2, 3) through the actual output path) ----------------

    #[test]
    fn single_anisotropic_sample_becomes_isotropic_max_with_identity_tf() {
        let mut core = arrived_core(T0);
        let output = core
            .on_imu(base_link_imu(T0 + MS, [1.0, 2.0, 3.0]), T0 + MS)
            .expect("pair completed");
        assert_eq!(
            angular_covariance(&output.twist_with_covariance_raw),
            [3.0, 3.0, 3.0]
        );
        assert_eq!(
            angular_covariance(&output.twist_with_covariance),
            [3.0, 3.0, 3.0]
        );
    }

    // The maximum is taken per sample before averaging:
    // (max(1, 2, 3) + max(4, 1, 1)) / 2 / 2 = 1.75 on all three axes.
    #[test]
    fn max_is_taken_per_sample_before_averaging() {
        let mut core = arrived_core(T0);
        core.on_imu(base_link_imu(T0 + MS, [0.0; 3]), T0 + MS)
            .expect("pair completed");
        assert!(core
            .on_imu(base_link_imu(T0 + 2 * MS, [1.0, 2.0, 3.0]), T0 + 2 * MS)
            .is_err());
        assert!(core
            .on_imu(base_link_imu(T0 + 3 * MS, [4.0, 1.0, 1.0]), T0 + 3 * MS)
            .is_err());
        let output = core
            .on_vehicle_twist(vehicle_twist_at(T0 + 4 * MS, 1.0, 0.0), T0 + 4 * MS)
            .expect("pair completed");
        for variance in angular_covariance(&output.twist_with_covariance_raw) {
            assert_close(variance, 1.75);
        }
    }

    // --- coordinate transform -------------------------------------------------------------

    // Non-identity IMU mounting: an IMU yawed by +90 deg about z relative to base_link.
    // A vector (x, y, z) in imu_link is (-y, x, z) in base_link. The covariance is still the
    // per-sample maximum, and the output frame is output_frame.
    #[test]
    fn rotates_angular_velocity_with_non_identity_mounting() {
        let mut listener = MockTransformListener::new();
        listener.add_transform("imu_link", "base_link", yaw_90_degrees());
        let mut core = core_with(GyroOdometerConfig::default(), listener);

        let imu = |t| imu_at("imu_link", t, Vector3::new(0.1, 0.2, 0.3), [1.0, 2.0, 3.0]);
        assert!(core.on_imu(imu(T0), T0).is_err());
        assert!(core
            .on_vehicle_twist(vehicle_twist_at(T0, 1.0, 0.0), T0)
            .is_err());
        let output = core.on_imu(imu(T0 + MS), T0 + MS).expect("pair completed");

        let twist = &output.twist_with_covariance_raw;
        assert_eq!(twist.header.frame_id, "base_link");
        assert_close(twist.twist.twist.angular.x, -0.2);
        assert_close(twist.twist.twist.angular.y, 0.1);
        assert_close(twist.twist.twist.angular.z, 0.3);
        assert_eq!(angular_covariance(twist), [3.0, 3.0, 3.0]);
    }

    // IMU rolled +90 deg relative to base_link (static TF parent base_link, child imu_link).
    // A vector (x, y, z) in imu_link is (x, -z, y) in base_link. This is the case that tells
    // the physical rotation from its inverse in angular.z: the inverse, which the reference
    // applies, would give (x, z, -y) = (0.1, 0.3, -0.2). See "Deliberate differences".
    #[test]
    fn rotates_angular_velocity_with_rolled_mounting_into_base_link() {
        let mut listener = MockTransformListener::new();
        let c = core::f64::consts::FRAC_1_SQRT_2;
        listener.add_transform(
            "imu_link",
            "base_link",
            Transform::try_new(Vector3::zeros(), Quaternion::new(c, c, 0.0, 0.0)).unwrap(),
        );
        let mut core = core_with(GyroOdometerConfig::default(), listener);

        let imu = |t| imu_at("imu_link", t, Vector3::new(0.1, 0.2, 0.3), [0.0; 3]);
        assert!(core.on_imu(imu(T0), T0).is_err());
        assert!(core
            .on_vehicle_twist(vehicle_twist_at(T0, 1.0, 0.0), T0)
            .is_err());
        let output = core.on_imu(imu(T0 + MS), T0 + MS).expect("pair completed");

        let angular = output.twist_with_covariance_raw.twist.twist.angular;
        assert_close(angular.x, 0.1);
        assert_close(angular.y, -0.3);
        assert_close(angular.z, 0.2);
    }

    // An IMU mounted upside down (roll 180 deg) flips the sign of y and z.
    #[test]
    fn rotates_angular_velocity_with_upside_down_mounting() {
        let mut listener = MockTransformListener::new();
        listener.add_transform(
            "imu_link",
            "base_link",
            Transform::try_new(Vector3::zeros(), Quaternion::new(0.0, 1.0, 0.0, 0.0)).unwrap(),
        );
        let mut core = core_with(GyroOdometerConfig::default(), listener);

        let imu = |t| imu_at("imu_link", t, Vector3::new(0.1, 0.2, 0.3), [0.0; 3]);
        assert!(core.on_imu(imu(T0), T0).is_err());
        assert!(core
            .on_vehicle_twist(vehicle_twist_at(T0, 1.0, 0.0), T0)
            .is_err());
        let output = core.on_imu(imu(T0 + MS), T0 + MS).expect("pair completed");

        let angular = output.twist_with_covariance_raw.twist.twist.angular;
        assert_close(angular.x, 0.1);
        assert_close(angular.y, -0.2);
        assert_close(angular.z, -0.3);
    }

    // The input frame (imu_link) is not passed through: the output is labelled output_frame.
    #[test]
    fn output_frame_id_is_output_frame() {
        let mut listener = MockTransformListener::new();
        listener.add_transform("imu_link", "base_link", Transform::identity());
        let mut core = core_with(GyroOdometerConfig::default(), listener);

        let imu = |t| imu_at("imu_link", t, Vector3::new(0.1, 0.2, 0.3), [0.0; 3]);
        assert!(core.on_imu(imu(T0), T0).is_err());
        assert!(core
            .on_vehicle_twist(vehicle_twist_at(T0, 1.0, 0.0), T0)
            .is_err());
        let output = core.on_imu(imu(T0 + MS), T0 + MS).expect("pair completed");
        assert_eq!(output.twist_with_covariance.header.frame_id, "base_link");
        assert_eq!(
            output.twist_with_covariance_raw.header.frame_id,
            "base_link"
        );
    }

    // A missing transform clears both queues and produces nothing (reference: TF lookup
    // returns nullptr).
    #[test]
    fn missing_transform_clears_queues_and_produces_nothing() {
        let mut core = default_core();
        let imu = |t| imu_at("imu_link", t, Vector3::new(0.1, 0.2, 0.3), [0.0; 3]);
        assert!(core.on_imu(imu(T0), T0).is_err());
        assert!(core
            .on_vehicle_twist(vehicle_twist_at(T0, 1.0, 0.0), T0)
            .is_err());
        assert_eq!(
            core.on_imu(imu(T0 + MS), T0 + MS).unwrap_err(),
            NoOutput::TransformUnavailable
        );
        assert_eq!(core.queue_sizes(), (0, 0));
    }

    // --- stale input ----------------------------------------------------------------------

    #[test]
    fn stale_vehicle_twist_times_out_and_clears_queues() {
        let mut core = arrived_core(T0);
        // The last vehicle twist is at T0; 300 ms later exceeds the 0.2 s default.
        let err = core
            .on_imu(base_link_imu(T0 + 300 * MS, [0.0; 3]), T0 + 300 * MS)
            .unwrap_err();
        match err {
            NoOutput::VehicleTwistTimeout { dt_sec } => assert_close(dt_sec, 0.3),
            other => panic!("unexpected {other:?}"),
        }
        assert_eq!(core.queue_sizes(), (0, 0));
    }

    #[test]
    fn stale_imu_times_out_and_clears_queues() {
        let mut core = arrived_core(T0);
        // 100 ms later both inputs are still fresh: a second vehicle twist is queued and the
        // core waits for an IMU message.
        let now = T0 + 100 * MS;
        assert_eq!(
            core.on_vehicle_twist(vehicle_twist_at(now, 1.0, 0.0), now)
                .unwrap_err(),
            NoOutput::ImuQueueEmpty
        );
        assert_eq!(core.queue_sizes(), (2, 0));

        // An IMU message stamped 250 ms before `now` is stale and clears the queued twists.
        let err = core
            .on_imu(base_link_imu(now - 250 * MS, [0.0; 3]), now)
            .unwrap_err();
        match err {
            NoOutput::ImuTimeout { dt_sec } => assert_close(dt_sec, 0.25),
            other => panic!("unexpected {other:?}"),
        }
        assert_eq!(core.queue_sizes(), (0, 0));
    }

    // The timeout uses |now - stamp|, so a stamp in the future also counts as stale.
    #[test]
    fn future_stamp_beyond_timeout_is_stale() {
        let mut core = arrived_core(T0);
        let err = core
            .on_imu(base_link_imu(T0 + 500 * MS, [0.0; 3]), T0 + MS)
            .unwrap_err();
        assert!(matches!(err, NoOutput::ImuTimeout { .. }));
    }

    // The check is `dt > message_timeout_sec` (strict), as in the reference. 200 ms converts to
    // exactly the f64 0.2, so the boundary is stable for the default timeout.
    #[test]
    fn input_exactly_at_the_timeout_is_still_fresh() {
        let mut core = arrived_core(T0);
        assert!(core
            .on_imu(base_link_imu(T0, [0.0; 3]), T0 + 200 * MS)
            .is_ok());
    }

    #[test]
    fn input_one_nanosecond_past_the_timeout_is_stale() {
        let mut core = arrived_core(T0);
        // Both latest stamps are T0; the vehicle twist is checked first.
        let err = core
            .on_imu(base_link_imu(T0, [0.0; 3]), T0 + 200 * MS + 1)
            .unwrap_err();
        assert!(matches!(err, NoOutput::VehicleTwistTimeout { .. }));
        assert_eq!(core.queue_sizes(), (0, 0));
    }

    // --- out-of-order input ---------------------------------------------------------------

    // Messages are used in arrival order, as in the reference: an older stamp arriving after a
    // newer one becomes the newest queued message, so the output stamp goes backwards.
    #[test]
    fn out_of_order_input_is_used_in_arrival_order() {
        let mut core = arrived_core(T0 + 10 * MS);
        let output = core
            .on_imu(base_link_imu(T0 + 10 * MS, [0.0; 3]), T0 + 10 * MS)
            .expect("pair completed");
        assert_eq!(
            output.twist_with_covariance_raw.header.timestamp,
            T0 + 10 * MS
        );

        assert!(core
            .on_vehicle_twist(vehicle_twist_at(T0 + 2 * MS, 1.0, 0.0), T0 + 11 * MS)
            .is_err());
        let output = core
            .on_imu(base_link_imu(T0 + 3 * MS, [0.0; 3]), T0 + 11 * MS)
            .expect("pair completed");
        assert_eq!(
            output.twist_with_covariance_raw.header.timestamp,
            T0 + 3 * MS
        );
    }

    // --- bounded queues ---------------------------------------------------------------------

    #[test]
    fn full_queue_drops_the_oldest_and_counts_it() {
        let config = GyroOdometerConfig {
            queue_size: 3,
            ..GyroOdometerConfig::default()
        };
        let mut core = core_with(config, MockTransformListener::new());
        assert!(core.on_imu(base_link_imu(T0, [0.0; 3]), T0).is_err());
        assert!(core
            .on_vehicle_twist(vehicle_twist_at(T0, 1.0, 0.0), T0)
            .is_err());
        core.on_imu(base_link_imu(T0, [0.0; 3]), T0)
            .expect("pair completed");

        // Five IMU messages while no vehicle twist is queued: the first two are dropped.
        for (i, wz) in [0.1, 0.2, 0.3, 0.4, 0.5].into_iter().enumerate() {
            let t = T0 + (i as u64 + 1) * MS;
            let imu = imu_at("base_link", t, Vector3::new(0.0, 0.0, wz), [0.0; 3]);
            assert_eq!(
                core.on_imu(imu, t).unwrap_err(),
                NoOutput::VehicleTwistQueueEmpty
            );
        }
        assert_eq!(core.queue_sizes(), (0, 3));
        assert_eq!(core.dropped_imus(), 2);
        assert_eq!(core.dropped_vehicle_twists(), 0);

        let output = core
            .on_vehicle_twist(vehicle_twist_at(T0 + 6 * MS, 1.0, 0.0), T0 + 6 * MS)
            .expect("pair completed");
        // Mean of the newest three: (0.3 + 0.4 + 0.5) / 3.
        assert_close(output.twist_with_covariance_raw.twist.twist.angular.z, 0.4);
    }

    #[test]
    fn full_vehicle_twist_queue_drops_the_oldest_and_counts_it() {
        let config = GyroOdometerConfig {
            queue_size: 2,
            ..GyroOdometerConfig::default()
        };
        let mut core = core_with(config, MockTransformListener::new());
        assert!(core.on_imu(base_link_imu(T0, [0.0; 3]), T0).is_err());
        for (i, vx) in [1.0, 2.0, 3.0].into_iter().enumerate() {
            let t = T0 + i as u64 * MS;
            assert!(core
                .on_vehicle_twist(vehicle_twist_at(t, vx, 0.0), t)
                .is_err());
        }
        assert_eq!(core.queue_sizes(), (2, 0));
        assert_eq!(core.dropped_vehicle_twists(), 1);

        let output = core
            .on_imu(base_link_imu(T0 + 3 * MS, [0.0; 3]), T0 + 3 * MS)
            .expect("pair completed");
        assert_close(output.twist_with_covariance_raw.twist.twist.linear.x, 2.5);
    }

    // --- stationary state -------------------------------------------------------------------

    // Reference publish_data: when |wz| < 0.01 and |vx| < 0.01 the published twist has zero
    // angular velocity; the raw topic keeps the measured values.
    #[test]
    fn stopped_vehicle_clears_angular_velocity_only_in_compensated_output() {
        let mut core = default_core();
        let small = Vector3::new(0.02, 0.03, 0.005);
        assert!(core
            .on_imu(imu_at("base_link", T0, small, [0.0; 3]), T0)
            .is_err());
        assert!(core
            .on_vehicle_twist(vehicle_twist_at(T0, 0.005, 0.0), T0)
            .is_err());
        let output = core
            .on_imu(imu_at("base_link", T0 + MS, small, [0.0; 3]), T0 + MS)
            .expect("pair completed");

        // |wz| = 0.005 < 0.01 and |vx| = 0.005 < 0.01: stopped.
        assert_eq!(output.twist_with_covariance_raw.twist.twist.angular, small);
        assert_eq!(
            output.twist_with_covariance.twist.twist.angular,
            Vector3::new(0.0, 0.0, 0.0)
        );
        assert_close(output.twist_with_covariance.twist.twist.linear.x, 0.005);
        assert_eq!(
            output.twist_with_covariance.twist.covariance,
            output.twist_with_covariance_raw.twist.covariance
        );
    }

    #[test]
    fn stop_compensation_needs_both_velocities_below_threshold() {
        let moving = |vx: f64, wz: f64| TwistWithCovarianceStamped {
            twist: TwistWithCovariance {
                twist: Twist {
                    linear: Vector3::new(vx, 0.0, 0.0),
                    angular: Vector3::new(0.0, 0.0, wz),
                },
                covariance: [0.0; 36],
            },
            ..generate_sample_velocity()
        };
        assert_close(
            apply_stop_compensation(&moving(0.005, 0.02))
                .twist
                .twist
                .angular
                .z,
            0.02,
        );
        assert_close(
            apply_stop_compensation(&moving(0.02, 0.005))
                .twist
                .twist
                .angular
                .z,
            0.005,
        );
        assert_close(
            apply_stop_compensation(&moving(0.005, 0.005))
                .twist
                .twist
                .angular
                .z,
            0.0,
        );
        // Thresholds are strict (< 0.01), as in the reference.
        assert_close(
            apply_stop_compensation(&moving(0.01, 0.005))
                .twist
                .twist
                .angular
                .z,
            0.005,
        );
    }
}
