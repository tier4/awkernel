//! Sends the EKF odometry to the host as JSON over UDP (read by
//! `awkernel_script/ekf_view/run_ekf_monitoring.py`).
//!
//! The sink node only stores the newest JSON in a slot; a separate task sends it when a new
//! one is there. Only the newest odometry matters, so an odometry that is replaced before it
//! is sent is skipped.

use alloc::{format, string::String, vec::Vec};
use awkernel_async_lib::net::IpAddr;
use awkernel_lib::sync::mutex::{MCSNode, Mutex};
use core::net::Ipv4Addr;
use core::time::Duration;
use ekf_localizer::EKFOdometry;

const INTERFACE_ID: u64 = 0;
const INTERFACE_ADDR: Ipv4Addr = Ipv4Addr::new(10, 0, 2, 64);
const DST_ADDR: Ipv4Addr = Ipv4Addr::new(10, 0, 2, 2);
const DST_PORT: u16 = 26099;
const POLL_INTERVAL: Duration = Duration::from_millis(5);

/// The newest odometry JSON and its sequence number.
static LATEST: Mutex<Option<(u64, String)>> = Mutex::new(None);

/// Replaces the odometry waiting to be sent.
pub fn publish(odometry: &EKFOdometry) {
    let json = to_json(odometry);
    let mut node = MCSNode::new();
    let mut latest = LATEST.lock(&mut node);
    let seq = (*latest).as_ref().map_or(0, |(seq, _)| seq.wrapping_add(1));
    *latest = Some((seq, json));
}

/// Configures the interface address, then spawns the sender task.
pub async fn start() {
    awkernel_lib::net::add_ipv4_addr(INTERFACE_ID, INTERFACE_ADDR, 24);
    log::info!(
        "odometry UDP: {} on interface {} -> {}:{}",
        INTERFACE_ADDR,
        INTERFACE_ID,
        DST_ADDR,
        DST_PORT
    );
    awkernel_async_lib::spawn("odometry_udp_sender".into(), sender_task(), crate::sched()).await;
}

async fn sender_task() {
    let mut socket = match awkernel_async_lib::net::udp::UdpSocket::bind_on_interface(
        INTERFACE_ID,
        &Default::default(),
    ) {
        Ok(socket) => socket,
        Err(e) => {
            log::error!("odometry UDP: failed to create a socket: {e:?}");
            return;
        }
    };

    let dst_addr = IpAddr::new_v4(DST_ADDR);
    let mut last_sent = None;
    loop {
        let newest = {
            let mut node = MCSNode::new();
            let latest = LATEST.lock(&mut node);
            match latest.as_ref() {
                Some((seq, json)) if last_sent != Some(*seq) => Some((*seq, json.clone())),
                _ => None,
            }
        };
        if let Some((seq, json)) = newest {
            last_sent = Some(seq);
            if let Err(e) = socket.send(json.as_bytes(), &dst_addr, DST_PORT).await {
                log::warn!("odometry UDP: send failed: {e:?}");
            }
        }
        awkernel_async_lib::sleep(POLL_INTERVAL).await;
    }
}

/// `nav_msgs/Odometry`-shaped JSON (the format `ekf_view` expects).
fn to_json(odom: &EKFOdometry) -> String {
    let pose = &odom.pose.pose;
    let twist = &odom.twist.twist;
    format!(
        concat!(
            r#"{{"header":{{"frame_id":"{}","timestamp":{}}},"child_frame_id":"{}","#,
            r#""pose":{{"pose":{{"position":{{"x":{:.6},"y":{:.6},"z":{:.6}}},"#,
            r#""orientation":{{"x":{:.6},"y":{:.6},"z":{:.6},"w":{:.6}}}}},"covariance":[{}]}},"#,
            r#""twist":{{"twist":{{"linear":{{"x":{:.6},"y":{:.6},"z":{:.6}}},"#,
            r#""angular":{{"x":{:.6},"y":{:.6},"z":{:.6}}}}},"covariance":[{}]}}}}"#
        ),
        odom.header.frame_id,
        odom.header.timestamp,
        odom.child_frame_id,
        pose.position.x,
        pose.position.y,
        pose.position.z,
        pose.orientation.x,
        pose.orientation.y,
        pose.orientation.z,
        pose.orientation.w,
        covariance_list(&odom.pose.covariance),
        twist.linear.x,
        twist.linear.y,
        twist.linear.z,
        twist.angular.x,
        twist.angular.y,
        twist.angular.z,
        covariance_list(&odom.twist.covariance),
    )
}

fn covariance_list(covariance: &[f64; 36]) -> String {
    covariance
        .iter()
        .map(|value| format!("{value:.6}"))
        .collect::<Vec<_>>()
        .join(",")
}
