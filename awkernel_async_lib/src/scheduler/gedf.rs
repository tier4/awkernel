//! A Global Earliest Deadline First (GEDF) scheduler.
//!
//! Every worker CPU can take every task, so the run queue is one binary heap
//! without CPU affinity.

use super::{take_head_if, ConditionalNext, HeadQueue, Scheduler, SchedulerType, Task};
use crate::{
    dag::calculate_and_update_dag_deadline,
    scheduler::{get_priority, request_preemption, GLOBAL_WAKE_GET_MUTEX},
    task::{PriorityValue, State, MAX_TASK_PRIORITY, NUM_TASK_IN_QUEUE},
};
use alloc::{collections::BinaryHeap, sync::Arc};
use awkernel_lib::{
    cpu::num_cpu,
    sync::mutex::{MCSNode, Mutex},
};
use core::{cmp::Reverse, sync::atomic::Ordering};

pub struct GEDFScheduler {
    data: Mutex<GEDFData>, // Run queue.
    priority: u8,
}

struct GEDFTask {
    task: Arc<Task>,
    key: GEDFKey,
}

/// The order of the run queue: `(absolute_deadline, wake_time, sequence)`.
/// `BinaryHeap` pops the greatest entry first, so the key is reversed: the
/// earliest absolute deadline is the head, and the earliest wake time breaks a
/// tie. `BinaryHeap` does not keep the insertion order of equal keys, so the
/// sequence number makes the entries with the same times FIFO.
type GEDFKey = Reverse<(u64, u64, u64)>;

impl PartialOrd for GEDFTask {
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq for GEDFTask {
    fn eq(&self, other: &Self) -> bool {
        self.key == other.key
    }
}

impl Ord for GEDFTask {
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        self.key.cmp(&other.key)
    }
}

impl Eq for GEDFTask {}

struct GEDFData {
    queue: BinaryHeap<GEDFTask>,

    /// The sequence number of the next entry.
    next_sequence: u64,
}

impl GEDFData {
    const fn new() -> Self {
        Self {
            queue: BinaryHeap::new(),
            next_sequence: 0,
        }
    }

    fn push(&mut self, task: Arc<Task>, absolute_deadline: u64, wake_time: u64) {
        let key = Reverse((absolute_deadline, wake_time, self.next_sequence));
        self.next_sequence += 1;
        self.queue.push(GEDFTask { task, key });
    }
}

impl HeadQueue for BinaryHeap<GEDFTask> {
    fn head(&self) -> Option<&Arc<Task>> {
        self.peek().map(|entry| &entry.task)
    }

    fn remove_head(&mut self) {
        self.pop();
    }
}

impl Scheduler for GEDFScheduler {
    fn wake_task(&self, task: Arc<Task>) {
        let (absolute_deadline, wake_time) = {
            let mut node_inner = MCSNode::new();
            let mut info = task.info.lock(&mut node_inner);
            let SchedulerType::GEDF(relative_deadline) = info.scheduler_type else {
                unreachable!("non-GEDF task routed to GEDF");
            };

            let wake_time = awkernel_lib::delay::uptime();
            let absolute_deadline = match &info.dag_info {
                Some(dag_info) => {
                    calculate_and_update_dag_deadline(dag_info, wake_time, info.state)
                }
                None => standalone_deadline(
                    info.state,
                    info.get_absolute_deadline(),
                    wake_time,
                    relative_deadline,
                ),
            };

            // `PriorityInfo` cannot hold a later deadline.
            let absolute_deadline = absolute_deadline.min(MAX_TASK_PRIORITY);

            task.priority
                .update_priority_info(self.priority, MAX_TASK_PRIORITY - absolute_deadline);
            info.update_absolute_deadline(absolute_deadline);

            (absolute_deadline, wake_time)
        };

        let mut node = MCSNode::new();
        let mut state = GLOBAL_WAKE_GET_MUTEX.lock(&mut node);

        // The task always goes to the run queue, so every CPU can take it.
        {
            let mut node_inner = MCSNode::new();
            let mut data = self.data.lock(&mut node_inner);
            data.push(task.clone(), absolute_deadline, wake_time);
            NUM_TASK_IN_QUEUE.fetch_add(1, Ordering::Relaxed);
        }

        // NOTE(atsushi421): Currently, preemption is requested regardless of the number of idle CPUs.
        // While this implementation easily prevents priority inversion, it may also cause unnecessary preemption.
        // Therefore, a more sophisticated implementation will be considered in the future.
        request_preemption(&mut state, &task, None, 0..num_cpu());

        // Every enqueue goes through this function, including the re-wakes
        // that bypass `ArcWake::wake`, so notify the primary CPU here to
        // wake an idle worker.
        //
        // This is done before the mutex is released: releasing it can
        // preempt the calling task, which would delay the notification.
        awkernel_lib::cpu::wake_cpu(0);
    }

    fn get_next(&self) -> Option<Arc<Task>> {
        match self.get_next_if(&|_| true) {
            ConditionalNext::Taken(task) => Some(task),
            ConditionalNext::Empty | ConditionalNext::Rejected => None,
        }
    }

    fn get_next_if(&self, pred: &dyn Fn(PriorityValue) -> bool) -> ConditionalNext {
        let mut node = MCSNode::new();
        let mut data = self.data.lock(&mut node);
        take_head_if(&mut data.queue, pred)
    }

    fn scheduler_name(&self) -> SchedulerType {
        SchedulerType::GEDF(0)
    }

    fn priority(&self) -> u8 {
        self.priority
    }
}

/// Return the absolute deadline of a task that belongs to no DAG.
///
/// A preempted task is woken to resume its job, not to release a new one, so
/// it keeps `current`, the deadline of the job. Otherwise, each preemption
/// would postpone the deadline. The same applies to a task that was dequeued
/// but could not run, because `do_preemption` failed to create a thread.
fn standalone_deadline(
    state: State,
    current: Option<u64>,
    wake_time: u64,
    relative_deadline: u64,
) -> u64 {
    match (state, current) {
        (State::Preempted, Some(deadline)) => deadline,
        _ => wake_time.saturating_add(relative_deadline),
    }
}

pub static SCHEDULER: GEDFScheduler = GEDFScheduler {
    data: Mutex::new(GEDFData::new()),
    priority: get_priority(&SchedulerType::GEDF(0)),
};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn preempted_task_keeps_its_deadline() {
        assert_eq!(standalone_deadline(State::Runnable, None, 10, 100), 110);
        assert_eq!(
            standalone_deadline(State::Preempted, Some(110), 60, 100),
            110
        );
        assert_eq!(
            standalone_deadline(State::Runnable, Some(110), 200, 100),
            300
        );
    }

    /// This is the only test that uses the run queue of `SCHEDULER`.
    #[test]
    fn huge_deadlines_are_clamped() {
        let spawn = |relative_deadline| {
            crate::task::spawn(
                "huge deadline".into(),
                async { Ok(()) },
                SchedulerType::GEDF(relative_deadline),
            )
        };
        let ids = [spawn(u64::MAX), spawn(1 << 56), spawn(1_000)];

        for id in [ids[2], ids[0], ids[1]] {
            let task = SCHEDULER.get_next().unwrap();
            assert_eq!(task.id, id);

            let mut node = MCSNode::new();
            let deadline = task.info.lock(&mut node).get_absolute_deadline().unwrap();
            assert_eq!(deadline == MAX_TASK_PRIORITY, id != ids[2]);
        }
        assert!(SCHEDULER.get_next().is_none());
    }

    #[test]
    fn equal_deadlines_are_fifo() {
        let mut heap: BinaryHeap<GEDFKey> = [
            (30, 1, 0),
            (10, 5, 1),
            (10, 5, 2),
            (20, 2, 3),
            (10, 5, 4),
            (10, 4, 5),
        ]
        .map(Reverse)
        .into();

        let order = core::iter::from_fn(|| heap.pop().map(|Reverse((_, _, sequence))| sequence));
        assert!(order.eq([5, 1, 2, 4, 3, 0]));
    }
}
