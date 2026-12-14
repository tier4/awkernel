#![no_std]

//! This test confirms that a task woken by a task that has disabled
//! interrupts is started by another CPU.
//!
//! The waker task disables interrupts, wakes a task of a higher priority, and
//! waits with interrupts disabled. The CPU of the waker task is the only CPU
//! that runs a task, so the preemption is requested on it, and it cannot
//! handle the request. The woken task must be taken by an idle CPU before
//! the waker task enables interrupts again.

use awkernel_async_lib::{scheduler::SchedulerType, sleep, spawn};
use awkernel_lib::{
    cpu::num_cpu,
    delay::wait_microsec,
    interrupt::InterruptGuard,
    sync::mutex::{MCSNode, Mutex},
};
use core::{
    future::poll_fn,
    sync::atomic::{AtomicBool, Ordering},
    task::{Poll, Waker},
    time::Duration,
};

/// The number of times the waker task wakes the woken task.
const NUM_ROUNDS: usize = 20;

/// The time for which the waker task waits for the woken task with
/// interrupts disabled.
const TIMEOUT: Duration = Duration::from_millis(500);

/// The time for which the waker task sleeps before each round, so that the
/// woken task waits for the next round and the other CPUs become idle.
const INTERVAL: Duration = Duration::from_millis(100);

/// The waker of the woken task.
static WAKER: Mutex<Option<Waker>> = Mutex::new(None);

/// Set by the waker task to release the woken task.
static RELEASED: AtomicBool = AtomicBool::new(false);

/// Set by the woken task when it has started.
static STARTED: AtomicBool = AtomicBool::new(false);

/// Wait until the waker task releases the calling task.
async fn wait_for_release() {
    poll_fn(|cx| {
        if RELEASED.swap(false, Ordering::AcqRel) {
            return Poll::Ready(());
        }

        {
            let mut node = MCSNode::new();
            let mut waker = WAKER.lock(&mut node);
            *waker = Some(cx.waker().clone());
        }

        // The waker task may have released this task before the waker was
        // stored.
        if RELEASED.swap(false, Ordering::AcqRel) {
            Poll::Ready(())
        } else {
            Poll::Pending
        }
    })
    .await
}

/// Release the woken task. This does not yield.
fn release() {
    RELEASED.store(true, Ordering::Release);

    let waker = {
        let mut node = MCSNode::new();
        let mut waker = WAKER.lock(&mut node);
        waker.take()
    };

    if let Some(waker) = waker {
        waker.wake();
    }
}

pub async fn run() {
    // The primary CPU runs no task, so two worker CPUs are required: one for
    // the waker task and another one for the woken task.
    if num_cpu() < 3 {
        log::warn!("test_wake_irq_disabled: skipped, because it requires 3 or more CPUs.");
        return;
    }

    spawn(
        "test_wake_irq_disabled: woken".into(),
        async move {
            loop {
                wait_for_release().await;
                STARTED.store(true, Ordering::Release);
            }
        },
        SchedulerType::PrioritizedFIFO(31),
    )
    .await;

    spawn(
        "test_wake_irq_disabled: waker".into(),
        async move {
            let mut num_failed = 0;

            for round in 0..NUM_ROUNDS {
                sleep(INTERVAL).await;

                STARTED.store(false, Ordering::Release);

                let started = {
                    let _int_guard = InterruptGuard::new();

                    release();

                    let mut started = false;
                    for _ in 0..TIMEOUT.as_millis() * 10 {
                        if STARTED.load(Ordering::Acquire) {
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
                        "test_wake_irq_disabled: round {round}: the woken task did not start while the waker task disabled interrupts."
                    );
                }
            }

            assert_eq!(
                num_failed, 0,
                "test_wake_irq_disabled: FAILED: the woken task was delayed in {num_failed} of {NUM_ROUNDS} rounds."
            );

            log::info!("test_wake_irq_disabled: PASSED ({NUM_ROUNDS} rounds)");
        },
        SchedulerType::PrioritizedFIFO(0),
    )
    .await;
}
