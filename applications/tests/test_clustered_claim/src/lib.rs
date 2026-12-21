#![no_std]

//! Tests for the preemption requests (claims) of clustered tasks.
//!
//! # Scenario 1
//!
//! This confirms that a CPU takes the clustered task that requested a
//! preemption on it, and not another task that requested it on another CPU.
//!
//! `low1` runs on CPU 1 and `low2` runs on CPU 2. `low1` has the lowest
//! priority. With interrupts disabled, `low1` wakes `t1` (CPUs {1, 2}, the
//! earlier deadline) and then `t2` (CPU {2}). `t1` requests a preemption on
//! CPU 1, and `t2` requests it on CPU 2. CPU 1 cannot handle the request, so
//! CPU 2 handles its request first.
//!
//! CPU 2 must take `t2`. If it took `t1`, the head of the run queue for it,
//! `t2` would wait until `t1` finishes, because CPU 2 is the only CPU `t2`
//! can run on.
//!
//! # Scenario 2
//!
//! This confirms that a task that loses its preemption request to a
//! clustered task requests a preemption on another CPU.
//!
//! Every worker CPU runs a PrioritizedFIFO task: `waker` has the lowest
//! priority, and the others are `filler`s. With interrupts disabled, `waker`
//! wakes `high` (PrioritizedFIFO) and then `pinned` (EDF, only the CPU of
//! `waker`). `high` requests a preemption on the CPU of `waker`, and `pinned`
//! replaces that request, because it can use no other CPU.
//!
//! `high` must preempt a `filler` on another CPU then. Otherwise, it would
//! wait until `pinned` finishes.

extern crate alloc;

use alloc::{format, sync::Arc, vec::Vec};
use awkernel_async_lib::{scheduler::SchedulerType, sleep, spawn};
use awkernel_lib::{
    cpu::{CpuSet, cpu_id, num_cpu},
    delay::wait_microsec,
    interrupt::InterruptGuard,
    sync::mutex::{MCSNode, Mutex},
};
use core::{
    future::poll_fn,
    sync::atomic::{AtomicBool, AtomicU8, Ordering},
    task::{Poll, Waker},
    time::Duration,
};

/// The number of times `low1` wakes `t1` and `t2`.
const NUM_ROUNDS: usize = 10;

/// The time for which `low1` waits for `t2` with interrupts disabled.
const TIMEOUT: Duration = Duration::from_millis(100);

/// The execution time of `t1`. It is longer than `TIMEOUT`, so `t2` does not
/// start in time if it waits for `t1`.
const T1_EXECUTION: Duration = Duration::from_millis(300);

/// The time for which `low1` sleeps before each round, so that `t1` of the
/// previous round finishes.
const INTERVAL: Duration = Duration::from_millis(500);

/// Relative deadlines in microseconds. `t1` is woken before `t2`, so the
/// deadline of `t1` is the earliest.
const T1_DEADLINE: u64 = 10_000;
const T2_DEADLINE: u64 = 20_000;
const LOW2_DEADLINE: u64 = 10_000_000;
const LOW1_DEADLINE: u64 = 20_000_000;

/// A task waits at a gate until another task releases it.
struct Gate {
    waker: Mutex<Option<Waker>>,
    released: AtomicBool,
}

impl Gate {
    const fn new() -> Self {
        Self {
            waker: Mutex::new(None),
            released: AtomicBool::new(false),
        }
    }

    /// Wait until `release()` is called.
    async fn wait(&self) {
        poll_fn(|cx| {
            if self.released.swap(false, Ordering::AcqRel) {
                return Poll::Ready(());
            }

            {
                let mut node = MCSNode::new();
                let mut waker = self.waker.lock(&mut node);
                *waker = Some(cx.waker().clone());
            }

            // `release()` may have been called before the waker was stored.
            if self.released.swap(false, Ordering::AcqRel) {
                Poll::Ready(())
            } else {
                Poll::Pending
            }
        })
        .await
    }

    /// Release the waiting task. This does not yield.
    fn release(&self) {
        self.released.store(true, Ordering::Release);

        let waker = {
            let mut node = MCSNode::new();
            let mut waker = self.waker.lock(&mut node);
            waker.take()
        };

        if let Some(waker) = waker {
            waker.wake();
        }
    }
}

static T1_GATE: Gate = Gate::new();
static T2_GATE: Gate = Gate::new();

/// Set by `t2` when it has started.
static T2_STARTED: AtomicBool = AtomicBool::new(false);

/// Set by `low1` when the test has finished.
static FINISHED: AtomicBool = AtomicBool::new(false);

pub async fn run() {
    // The primary CPU runs no task, so CPUs 1 and 2 are required.
    if num_cpu() < 3 {
        log::warn!("test_clustered_claim: skipped, because it requires 3 or more CPUs.");
        return;
    }

    // The scenarios use the same CPUs, so they run one by one.
    scenario1().await;
    scenario2().await;
}

async fn scenario1() {
    let cpu1 = CpuSet::empty().with(1);
    let cpu2 = CpuSet::empty().with(2);
    let cpu1_2 = cpu1.with(2);

    spawn(
        "test_clustered_claim: t1".into(),
        async move {
            loop {
                T1_GATE.wait().await;
                wait_microsec(T1_EXECUTION.as_micros() as u64);
            }
        },
        SchedulerType::EDF(T1_DEADLINE, cpu1_2),
    )
    .await;

    spawn(
        "test_clustered_claim: t2".into(),
        async move {
            loop {
                T2_GATE.wait().await;
                T2_STARTED.store(true, Ordering::Release);
            }
        },
        SchedulerType::EDF(T2_DEADLINE, cpu2),
    )
    .await;

    // `low2` keeps CPU 2 busy, so that `t2` has to preempt it.
    spawn(
        "test_clustered_claim: low2".into(),
        async move {
            while !FINISHED.load(Ordering::Acquire) {
                wait_microsec(100);
            }
        },
        SchedulerType::EDF(LOW2_DEADLINE, cpu2),
    )
    .await;

    let low1 = spawn(
        "test_clustered_claim: low1".into(),
        async move {
            let mut num_failed = 0;

            for round in 0..NUM_ROUNDS {
                sleep(INTERVAL).await;

                T2_STARTED.store(false, Ordering::Release);

                let started = {
                    let _int_guard = InterruptGuard::new();

                    T1_GATE.release();
                    T2_GATE.release();

                    let mut started = false;
                    for _ in 0..TIMEOUT.as_millis() * 10 {
                        if T2_STARTED.load(Ordering::Acquire) {
                            started = true;
                            break;
                        }
                        wait_microsec(100);
                    }

                    started
                };

                if !started {
                    num_failed += 1;
                    log::error!(
                        "test_clustered_claim: scenario 1: round {round}: t2 did not start while t1 was waiting for CPU 1."
                    );
                }
            }

            FINISHED.store(true, Ordering::Release);

            assert_eq!(
                num_failed, 0,
                "test_clustered_claim: scenario 1: FAILED: t2 was delayed in {num_failed} of {NUM_ROUNDS} rounds."
            );

            log::info!("test_clustered_claim: scenario 1: PASSED ({NUM_ROUNDS} rounds)");
        },
        SchedulerType::EDF(LOW1_DEADLINE, cpu1),
    )
    .await;

    // `low1` panics if the scenario fails. The next scenario runs anyway.
    let _ = low1.join().await;
}

static HIGH_GATE: Gate = Gate::new();

/// Set by `high` when it has started.
static HIGH_STARTED: AtomicBool = AtomicBool::new(false);

/// The result of a round, set by `pinned`.
static RESULT: AtomicU8 = AtomicU8::new(RESULT_NONE);
const RESULT_NONE: u8 = 0;
const RESULT_STARTED: u8 = 1;
const RESULT_DELAYED: u8 = 2;

/// Set by `waker` when scenario 2 has finished.
static FINISHED2: AtomicBool = AtomicBool::new(false);

async fn scenario2() {
    let num_cpu = num_cpu();

    // `pinned` of each CPU. `waker` is not pinned, so it wakes the one of the
    // CPU it runs on.
    let pinned_gates: Arc<Vec<Gate>> = Arc::new((0..num_cpu).map(|_| Gate::new()).collect());

    for cpu in 1..num_cpu {
        let gates = pinned_gates.clone();

        spawn(
            format!("test_clustered_claim: pinned {cpu}").into(),
            async move {
                loop {
                    gates[cpu].wait().await;

                    // `high` must start while this task runs.
                    let mut result = RESULT_DELAYED;
                    for _ in 0..TIMEOUT.as_millis() * 10 {
                        if HIGH_STARTED.load(Ordering::Acquire) {
                            result = RESULT_STARTED;
                            break;
                        }
                        wait_microsec(100);
                    }

                    RESULT.store(result, Ordering::Release);
                }
            },
            SchedulerType::EDF(T1_DEADLINE, CpuSet::empty().with(cpu)),
        )
        .await;
    }

    spawn(
        "test_clustered_claim: high".into(),
        async move {
            loop {
                HIGH_GATE.wait().await;
                HIGH_STARTED.store(true, Ordering::Release);
            }
        },
        SchedulerType::PrioritizedFIFO(10),
    )
    .await;

    // With `waker`, the fillers keep every worker CPU busy.
    for i in 0..num_cpu - 2 {
        spawn(
            format!("test_clustered_claim: filler {i}").into(),
            async move {
                while !FINISHED2.load(Ordering::Acquire) {
                    wait_microsec(100);
                }
            },
            SchedulerType::PrioritizedFIFO(1),
        )
        .await;
    }

    let gates = pinned_gates.clone();

    let waker = spawn(
        "test_clustered_claim: waker".into(),
        async move {
            let mut num_failed = 0;

            for round in 0..NUM_ROUNDS {
                sleep(INTERVAL).await;

                HIGH_STARTED.store(false, Ordering::Release);
                RESULT.store(RESULT_NONE, Ordering::Release);

                {
                    // This task stays on the CPU while it wakes the tasks,
                    // and the CPU handles the requests after both of them
                    // have been made.
                    let _int_guard = InterruptGuard::new();

                    HIGH_GATE.release();
                    gates[cpu_id()].release();
                }

                // `pinned` preempts this task and sets the result.
                while RESULT.load(Ordering::Acquire) == RESULT_NONE {
                    wait_microsec(100);
                }

                if RESULT.load(Ordering::Acquire) != RESULT_STARTED {
                    num_failed += 1;
                    log::error!(
                        "test_clustered_claim: scenario 2: round {round}: high did not start while pinned was running."
                    );
                }
            }

            FINISHED2.store(true, Ordering::Release);

            assert_eq!(
                num_failed, 0,
                "test_clustered_claim: scenario 2: FAILED: high was delayed in {num_failed} of {NUM_ROUNDS} rounds."
            );

            log::info!("test_clustered_claim: scenario 2: PASSED ({NUM_ROUNDS} rounds)");
        },
        SchedulerType::PrioritizedFIFO(0),
    )
    .await;

    let _ = waker.join().await;
}
