#![no_std]

use awkernel_async_lib::scheduler::SchedulerType;
use awkernel_lib::{
    cpu::CpuSet,
    dvfs::{Result, get_curr_cpu_freq, get_max_cpu_freq, get_min_cpu_freq},
    time::Instant,
};
use core::time::Duration;

extern crate alloc;

const APP_NAME: &str = "test DVFS";

/// The CPU where the test runs. CPU 0 is reserved for the primary core.
const TEST_CPU: usize = 1;
/// Relative deadline of the (otherwise irrelevant) EDF task, in milliseconds.
const DEADLINE: u64 = 1_000;

const NUM_LOOP: usize = 1_000_000;
const SEMI_PERIOD: Duration = Duration::from_secs(5);

pub async fn run() {
    let mut cpu_set = CpuSet::empty();
    cpu_set.insert(TEST_CPU);

    let min_freq = match get_min_cpu_freq() {
        Ok(freq) => freq,
        Err(_) => {
            log::error!("Failed to get minimum CPU frequency");
            return;
        }
    };

    awkernel_async_lib::spawn_with_freq(
        APP_NAME.into(),
        test_dvfs(cpu_set),
        SchedulerType::EDF(DEADLINE, cpu_set),
        min_freq,
    )
    .await;
}

// This task must be pinned to specific CPU in case of different frequency bounds
async fn test_dvfs(cpu_set: CpuSet) -> Result<()> {
    let cpuid = awkernel_lib::cpu::cpu_id();
    let min = get_min_cpu_freq()?;
    let max = get_max_cpu_freq()?;
    log::info!("CPU#{cpuid}: min = {min} Hz, max = {max} Hz");

    let mut next = Instant::now();
    let mut high = false;

    loop {
        high = !high;
        let target = if high { max } else { min };

        log::info!("CPU#{cpuid}: spawning measurement task with target = {target} Hz");
        awkernel_async_lib::spawn_with_freq(
            "test DVFS measurements".into(),
            measure_dvfs(),
            SchedulerType::EDF(DEADLINE, cpu_set),
            target,
        )
        .await;

        next += SEMI_PERIOD;
        awkernel_async_lib::sleep_until(next).await;
    }
}

async fn measure_dvfs() -> Result<()> {
    let cpuid = awkernel_lib::cpu::cpu_id();

    // Measure the current CPU frequency while keeping interrupts disabled.
    let int_guard = awkernel_lib::interrupt::InterruptGuard::new();
    let current = get_curr_cpu_freq()?;
    let start = Instant::now();
    for _ in 0..NUM_LOOP {
        core::hint::black_box(());
    }
    let t = start.elapsed();
    drop(int_guard);

    log::info!("CPU#{cpuid}: measured frequency = {current} Hz, black-box delay = {t:?}");
    // busy-wait to see the effect of the operating frequency
    awkernel_lib::delay::wait_millisec(DEADLINE / 2);

    Ok(())
}
