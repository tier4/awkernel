//! A prioritized FIFO scheduler.

use super::{take_head_if, ConditionalNext, HeadQueue, Scheduler, SchedulerType, Task};
use crate::scheduler::{request_preemption, GLOBAL_WAKE_GET_MUTEX};
use crate::task::{set_current_task, PriorityValue, NUM_TASK_IN_QUEUE};
use crate::{scheduler::get_priority, task::State};
use alloc::sync::Arc;
use awkernel_lib::cpu::num_cpu;
use awkernel_lib::priority_queue::PriorityQueue;
use awkernel_lib::sync::mutex::{MCSNode, Mutex};
use core::sync::atomic::Ordering;

pub struct PrioritizedFIFOScheduler {
    data: Mutex<Option<PrioritizedFIFOData>>, // Run queue.
    priority: u8,
}

struct PrioritizedFIFOTask {
    task: Arc<Task>,
    _priority: u8,
}

struct PrioritizedFIFOData {
    queue: PriorityQueue<PrioritizedFIFOTask>,
}

impl PrioritizedFIFOData {
    fn new() -> Self {
        Self {
            queue: PriorityQueue::new(),
        }
    }
}

impl HeadQueue for PriorityQueue<PrioritizedFIFOTask> {
    fn head(&self) -> Option<&Arc<Task>> {
        self.peek().map(|entry| &entry.task)
    }

    fn remove_head(&mut self) {
        self.pop();
    }
}

impl Scheduler for PrioritizedFIFOScheduler {
    fn wake_task(&self, task: Arc<Task>) {
        let priority = {
            let mut node_inner = MCSNode::new();
            let info = task.info.lock(&mut node_inner);
            match info.scheduler_type {
                SchedulerType::PrioritizedFIFO(p) => p,
                _ => unreachable!(),
            }
        };

        let mut node = MCSNode::new();
        let mut state = GLOBAL_WAKE_GET_MUTEX.lock(&mut node);

        // The task always goes to the run queue, so every CPU can take it.
        {
            let mut node_inner = MCSNode::new();
            let mut data = self.data.lock(&mut node_inner);
            let internal_data = data.get_or_insert_with(PrioritizedFIFOData::new);
            internal_data.queue.push(
                priority,
                PrioritizedFIFOTask {
                    task: task.clone(),
                    _priority: priority,
                },
            );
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
            let task = data.queue.pop()?;
            NUM_TASK_IN_QUEUE.fetch_sub(1, Ordering::Relaxed);

            // Make the state of the task Running.
            {
                let mut node = MCSNode::new();
                let mut task_info = task.task.info.lock(&mut node);

                if matches!(task_info.state, State::Terminated | State::Panicked) {
                    continue;
                }

                task_info.state = State::Running;
                set_current_task(awkernel_lib::cpu::cpu_id(), task.task.id);
            }

            return Some(task.task);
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
        SchedulerType::PrioritizedFIFO(0)
    }

    fn priority(&self) -> u8 {
        self.priority
    }
}

pub static SCHEDULER: PrioritizedFIFOScheduler = PrioritizedFIFOScheduler {
    data: Mutex::new(None),
    priority: get_priority(&SchedulerType::PrioritizedFIFO(0)),
};
