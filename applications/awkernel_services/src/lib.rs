#![no_std]

extern crate alloc;

mod buffered_logger;
mod network_service;

use core::time::Duration;

const NETWORK_SERVICE_NAME: &str = "[Awkernel] network service";
const BUFFERED_LOGGER_NAME: &str = "[Awkernel] buffered logger service";
const DISPLAY_SERVICE_NAME: &str = "[Awkernel] display service";

pub async fn run() {
    awkernel_async_lib::spawn(
        BUFFERED_LOGGER_NAME.into(),
        buffered_logger::run(),
        awkernel_async_lib::scheduler::SchedulerType::PrioritizedFIFO(0),
    )
    .await;

    awkernel_async_lib::spawn(
        NETWORK_SERVICE_NAME.into(),
        network_service::run(),
        awkernel_async_lib::scheduler::SchedulerType::PrioritizedFIFO(0),
    )
    .await;

    awkernel_async_lib::spawn(
        DISPLAY_SERVICE_NAME.into(),
        awkernel_display::run(),
        awkernel_async_lib::scheduler::SchedulerType::PrioritizedFIFO(0),
    )
    .await;

    awkernel_async_lib::sleep(Duration::from_secs(1)).await;
    awkernel_shell::init();
}

#[cfg(feature = "dvfs")]
pub async fn run_with_freq(freq: u64) {
    let scheduler = awkernel_async_lib::scheduler::SchedulerType::PrioritizedFIFO(0);

    awkernel_async_lib::spawn_with_freq(
        BUFFERED_LOGGER_NAME.into(),
        buffered_logger::run(),
        scheduler,
        freq,
    )
    .await;

    awkernel_async_lib::spawn_with_freq(
        NETWORK_SERVICE_NAME.into(),
        network_service::run(),
        scheduler,
        freq,
    )
    .await;

    awkernel_async_lib::spawn_with_freq(
        DISPLAY_SERVICE_NAME.into(),
        awkernel_display::run(),
        scheduler,
        freq,
    )
    .await;

    awkernel_async_lib::sleep(Duration::from_secs(1)).await;
    awkernel_shell::init_with_freq(freq);
}
