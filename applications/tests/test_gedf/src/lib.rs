#![no_std]

extern crate alloc;

use awkernel_async_lib::{scheduler::SchedulerType, sleep, spawn};
use awkernel_lib::{
    cpu::{cpu_id, num_cpu},
    delay::wait_microsec,
};
use core::{
    sync::atomic::{AtomicBool, AtomicUsize, Ordering},
    time::Duration,
};

pub async fn run() {
    wait_microsec(2_000_000);

    if num_cpu() < 2 {
        log::warn!("test_gedf: requires at least 2 CPUs, skipping");
        return;
    }

    test_preemption().await;
    sleep(Duration::from_secs(5)).await;
    test_deadline_order().await;
    sleep(Duration::from_secs(5)).await;
    test_preempted_deadline().await;
}

/// Number of `test_preemption` filler tasks that finished their job.
static FILLERS_DONE: AtomicUsize = AtomicUsize::new(0);

/// Test 0: Verify that an earlier deadline preempts a later one.
///
/// One filler per worker core keeps every worker busy. `urgent` wakes from
/// its sleep while the fillers run and must preempt one of them, which means
/// that it runs before any filler finishes. No task may run on CPU 0.
async fn test_preemption() {
    log::info!("=== test_gedf preemption start ===");

    spawn(
        "gedf_urgent".into(),
        async move {
            sleep(Duration::from_millis(200)).await;
            let actual = cpu_id();
            let done = FILLERS_DONE.load(Ordering::Relaxed);
            if actual != 0 && done == 0 {
                log::info!("gedf_preemption: urgent preempted a filler on cpu {actual} [OK]");
            } else {
                log::error!(
                    "gedf_preemption: urgent ran on cpu {actual} after {done} fillers finished [FAIL]"
                );
            }
        },
        SchedulerType::GEDF(300_000),
    )
    .await;

    for i in 1..num_cpu() {
        spawn(
            alloc::format!("gedf_filler{i}").into(),
            async move {
                let actual = cpu_id();
                if actual == 0 {
                    log::error!("gedf_preemption: filler {i} ran on cpu 0 [FAIL]");
                }
                wait_microsec(1_000_000);
                FILLERS_DONE.fetch_add(1, Ordering::Relaxed);
            },
            SchedulerType::GEDF(10_000_000),
        )
        .await;
    }
}

/// Keep every worker but one busy for 3 seconds.
async fn spawn_blockers() {
    for i in 2..num_cpu() {
        spawn(
            alloc::format!("gedf_blocker{i}").into(),
            async move { wait_microsec(3_000_000) },
            SchedulerType::GEDF(1_000),
        )
        .await;
    }
}

/// Number of `test_deadline_order` tasks that have started.
static STARTED: AtomicUsize = AtomicUsize::new(0);

/// Number of tasks that `test_deadline_order` queues.
const NUM_ORDERED: usize = 4;

/// Test 1: Verify that queued tasks run in the order of their deadlines.
///
/// Every worker but one runs a blocker until the test ends. The remaining
/// worker runs `spawner`, which has an earlier deadline than the tasks it
/// spawns, so they stay queued until it finishes. They are spawned from the
/// latest deadline to the earliest and must start in the reverse order.
async fn test_deadline_order() {
    log::info!("=== test_gedf deadline order start ===");

    spawn_blockers().await;

    spawn(
        "gedf_spawner".into(),
        async move {
            // Wait until every blocker runs.
            wait_microsec(500_000);

            for i in (0..NUM_ORDERED).rev() {
                spawn(
                    alloc::format!("gedf_ordered{i}").into(),
                    async move {
                        let order = STARTED.fetch_add(1, Ordering::Relaxed);
                        if order == i {
                            log::info!("gedf_order: task {i} started as number {order} [OK]");
                        } else {
                            log::error!("gedf_order: task {i} started as number {order} [FAIL]");
                        }
                        wait_microsec(100_000);
                    },
                    SchedulerType::GEDF(10_000_000 + i as u64 * 1_000_000),
                )
                .await;
            }
        },
        SchedulerType::GEDF(2_000),
    )
    .await;
}

/// True if the preempted task of `test_preempted_deadline` has finished.
static PREEMPTED_DONE: AtomicBool = AtomicBool::new(false);

/// Test 2: Verify that a preemption does not postpone the deadline.
///
/// On the worker without a blocker, `preemptor` preempts `preempted` 200 ms
/// after the release and then releases `later`. The deadlines are 2.0 s for
/// `preempted` and about 2.1 s for `later`, so `preempted` must finish first.
/// If the preemption renewed the deadline of `preempted`, it would be 2.2 s.
async fn test_preempted_deadline() {
    log::info!("=== test_gedf preempted deadline start ===");

    spawn_blockers().await;
    sleep(Duration::from_millis(200)).await;

    spawn(
        "gedf_preemptor".into(),
        async move {
            sleep(Duration::from_millis(200)).await;
            wait_microsec(100_000);
            spawn(
                "gedf_later".into(),
                async move {
                    if PREEMPTED_DONE.load(Ordering::Relaxed) {
                        log::info!("gedf_preempted_deadline: earlier deadline first [OK]");
                    } else {
                        log::error!("gedf_preempted_deadline: later deadline first [FAIL]");
                    }
                },
                SchedulerType::GEDF(1_800_000),
            )
            .await;
            wait_microsec(100_000);
        },
        SchedulerType::GEDF(10_000),
    )
    .await;

    spawn(
        "gedf_preempted".into(),
        async move {
            wait_microsec(600_000);
            PREEMPTED_DONE.store(true, Ordering::Relaxed);
        },
        SchedulerType::GEDF(2_000_000),
    )
    .await;
}
