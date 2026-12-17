#![cfg_attr(not(feature = "std"), no_std)]

extern crate alloc;

use alloc::borrow::Cow;

pub async fn run() -> Result<(), Cow<'static, str>> {
    awkernel_services::run().await;
    run_tasks().await
}

#[cfg(feature = "dvfs")]
pub async fn run_with_freq(freq: u64) -> Result<(), Cow<'static, str>> {
    awkernel_services::run_with_freq(freq).await;
    run_tasks().await
}

pub async fn run_tasks() -> Result<(), Cow<'static, str>> {
    #[cfg(feature = "autoware")]
    autoware::run().await; // run the autoware application

    #[cfg(feature = "rd_gen_to_dags")]
    rd_gen_to_dags::run().await; // run the rd_gen_to_dags application

    #[cfg(feature = "test_network")]
    test_network::run().await; // test for network

    #[cfg(feature = "test_pubsub")]
    test_pubsub::run().await; // test for pubsub

    #[cfg(feature = "test_rpi_hal")]
    test_rpi_hal::run().await; // test for RPi HAL

    #[cfg(feature = "test_graphics")]
    test_graphics::run().await; // test for graphics

    #[cfg(feature = "test_prioritized_fifo")]
    test_prioritized_fifo::run().await; // test for prioritized_fifo

    #[cfg(feature = "test_multi_prioritized_scheduler")]
    test_multi_prioritized_scheduler::run().await; // test for multi prioritized scheduler

    #[cfg(feature = "test_prioritized_rr")]
    test_prioritized_rr::run().await; // test for prioritized_rr

    #[cfg(feature = "test_async_mutex")]
    test_async_mutex::run().await; // test for async_mutex

    #[cfg(feature = "test_measure_channel")]
    test_measure_channel::run().await; // measure channel

    #[cfg(feature = "test_measure_channel_heavy")]
    test_measure_channel_heavy::run().await; // measure channel heavy

    #[cfg(feature = "test_dag")]
    test_dag::run().await;

    #[cfg(feature = "test_dvfs")]
    test_dvfs::run().await; // test for DVFS

    #[cfg(feature = "test_raspi_dvfs")]
    test_raspi_dvfs::run().await; // test for Raspberry Pi firmware mailbox DVFS

    #[cfg(feature = "test_voluntary_preemption")]
    test_voluntary_preemption::run().await; // test for voluntary preemption

    #[cfg(feature = "test_wake_irq_disabled")]
    test_wake_irq_disabled::run().await; // test for waking a task with interrupts disabled

    #[cfg(feature = "test_clustered_claim")]
    test_clustered_claim::run().await; // test for the preemption request of a clustered task

    #[cfg(feature = "test_edf")]
    test_edf::run().await; // test for EDF scheduler

    #[cfg(feature = "test_gedf")]
    test_gedf::run().await; // test for Global Earliest Deadline First scheduler

    #[cfg(feature = "test_llft")]
    test_llft::run().await;

    #[cfg(feature = "test_dvfs_task")]
    test_dvfs_task::run().await; // test for per-task frequency

    Ok(())
}
