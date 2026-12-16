//! A Global Earliest Deadline First (GEDF) scheduler.
//!
//! Every worker CPU can take every task, so the run queue is one binary heap
//! without CPU affinity.

use super::{take_head_if, ConditionalNext, HeadQueue, Scheduler, SchedulerType, Task};
use crate::{
    dag::calculate_and_update_dag_deadline,
    scheduler::{get_priority, request_preemption, GLOBAL_WAKE_GET_MUTEX},
    task::{set_current_task, PriorityValue, State, MAX_TASK_PRIORITY, NUM_TASK_IN_QUEUE},
};
use alloc::{collections::BinaryHeap, sync::Arc};
use awkernel_lib::{
    cpu::num_cpu,
    sync::mutex::{MCSNode, Mutex},
};
use core::{cmp::Reverse, sync::atomic::Ordering};

pub struct GEDFScheduler {
    data: Mutex<Option<GEDFData>>, // Run queue.
    priority: u8,
}

struct GEDFTask {
    task: Arc<Task>,
    key: GEDFKey,
}

/// The order of the run queue. `BinaryHeap` pops the greatest entry first, so
/// the fields are reversed: the earliest absolute deadline is the head, and
/// the earliest wake time breaks a tie.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct GEDFKey {
    absolute_deadline: Reverse<u64>,
    wake_time: Reverse<u64>,
}

impl GEDFKey {
    fn new(absolute_deadline: u64, wake_time: u64) -> Self {
        Self {
            absolute_deadline: Reverse(absolute_deadline),
            wake_time: Reverse(wake_time),
        }
    }
}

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
}

impl GEDFData {
    fn new() -> Self {
        Self {
            queue: BinaryHeap::new(),
        }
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
        let key = {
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

            task.priority
                .update_priority_info(self.priority, MAX_TASK_PRIORITY - absolute_deadline);
            info.update_absolute_deadline(absolute_deadline);

            GEDFKey::new(absolute_deadline, wake_time)
        };

        let mut node = MCSNode::new();
        let mut state = GLOBAL_WAKE_GET_MUTEX.lock(&mut node);

        // The task always goes to the run queue, so every CPU can take it.
        {
            let mut node_inner = MCSNode::new();
            let mut data = self.data.lock(&mut node_inner);
            let internal_data = data.get_or_insert_with(GEDFData::new);
            internal_data.queue.push(GEDFTask {
                task: task.clone(),
                key,
            });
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
        let mut node = MCSNode::new();
        let mut data = self.data.lock(&mut node);

        #[allow(clippy::question_mark)]
        let data = match data.as_mut() {
            Some(data) => data,
            None => return None,
        };

        loop {
            // Pop a task from the run queue.
            let task = data.queue.pop()?.task;
            NUM_TASK_IN_QUEUE.fetch_sub(1, Ordering::Relaxed);

            // Make the state of the task Running.
            {
                let mut node = MCSNode::new();
                let mut task_info = task.info.lock(&mut node);

                if matches!(task_info.state, State::Terminated | State::Panicked) {
                    continue;
                }

                task_info.state = State::Running;
                set_current_task(awkernel_lib::cpu::cpu_id(), task.id);
            }

            return Some(task);
        }
    }

    fn get_next_if(&self, pred: &dyn Fn(PriorityValue) -> bool) -> ConditionalNext {
        let mut node = MCSNode::new();
        let mut data = self.data.lock(&mut node);

        match (*data).as_mut() {
            Some(data) => take_head_if(&mut data.queue, pred),
            None => ConditionalNext::Empty,
        }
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
/// would postpone the deadline.
fn standalone_deadline(
    state: State,
    current: Option<u64>,
    wake_time: u64,
    relative_deadline: u64,
) -> u64 {
    match (state, current) {
        (State::Preempted, Some(deadline)) => deadline,
        _ => wake_time + relative_deadline,
    }
}

pub static SCHEDULER: GEDFScheduler = GEDFScheduler {
    data: Mutex::new(None),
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

    #[test]
    fn earliest_deadline_then_earliest_wake_is_the_head() {
        let mut heap = BinaryHeap::from([
            GEDFKey::new(30, 1),
            GEDFKey::new(10, 5),
            GEDFKey::new(20, 2),
            GEDFKey::new(10, 4),
        ]);

        assert_eq!(heap.pop(), Some(GEDFKey::new(10, 4)));
        assert_eq!(heap.pop(), Some(GEDFKey::new(10, 5)));
        assert_eq!(heap.pop(), Some(GEDFKey::new(20, 2)));
        assert_eq!(heap.pop(), Some(GEDFKey::new(30, 1)));
        assert_eq!(heap.pop(), None);
    }
}
