//! A Priority Based RR scheduler

use super::{take_head_if, ConditionalNext, HeadQueue, Scheduler, SchedulerType, Task};
use crate::{
    scheduler::{
        get_priority, peek_next_task_priority, request_preemption, send_preemption_request, Claim,
        GLOBAL_WAKE_GET_MUTEX,
    },
    task::{get_current_task, get_task, set_current_task, PriorityValue, State, NUM_TASK_IN_QUEUE},
};
use alloc::sync::Arc;
use awkernel_lib::cpu::num_cpu;
use awkernel_lib::priority_queue::PriorityQueue;
use awkernel_lib::sync::mutex::{MCSNode, Mutex};
use core::sync::atomic::Ordering;
use core::time::Duration;

pub struct PrioritizedRRScheduler {
    // Time quantum
    interval: u64,
    data: Mutex<Option<PrioritizedRRData>>,
    priority: u8,
}

struct PrioritizedRRTask {
    task: Arc<Task>,
    _priority: u8,
}

struct PrioritizedRRData {
    queue: PriorityQueue<PrioritizedRRTask>,
}

impl PrioritizedRRData {
    fn new() -> Self {
        Self {
            queue: PriorityQueue::new(),
        }
    }
}

impl HeadQueue for PriorityQueue<PrioritizedRRTask> {
    fn head(&self) -> Option<&Arc<Task>> {
        self.peek().map(|entry| &entry.task)
    }

    fn remove_head(&mut self) {
        self.pop();
    }
}

impl Scheduler for PrioritizedRRScheduler {
    fn wake_task(&self, task: Arc<Task>) {
        let priority = {
            let mut node_inner = MCSNode::new();
            let info = task.info.lock(&mut node_inner);
            match info.scheduler_type {
                SchedulerType::PrioritizedRR(p) => p,
                _ => unreachable!(),
            }
        };

        let mut node = MCSNode::new();
        let mut state = GLOBAL_WAKE_GET_MUTEX.lock(&mut node);

        // The task always goes to the run queue, so every CPU can take it.
        {
            let mut node_inner = MCSNode::new();
            let mut data = self.data.lock(&mut node_inner);
            let internal_data = data.get_or_insert_with(PrioritizedRRData::new);
            internal_data.queue.push(
                priority,
                PrioritizedRRTask {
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
        let mut guard = self.data.lock(&mut node);

        #[allow(clippy::question_mark)]
        let data = match guard.as_mut() {
            Some(data) => data,
            None => return None,
        };

        while let Some(rr_task) = data.queue.pop() {
            NUM_TASK_IN_QUEUE.fetch_sub(1, Ordering::Relaxed);
            {
                let mut node = MCSNode::new();
                let mut task_info = rr_task.task.info.lock(&mut node);

                if matches!(task_info.state, State::Terminated | State::Panicked) {
                    continue;
                }

                task_info.state = State::Running;

                // Start the time quantum before the task becomes
                // visible as the running task. `run_main` updates the
                // time only later, and a stale time would let
                // `invoke_preemption_tick` rotate the task out before
                // it runs.
                task_info.update_last_executed();
                set_current_task(awkernel_lib::cpu::cpu_id(), rr_task.task.id);
            }

            return Some(rr_task.task);
        }

        None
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
        SchedulerType::PrioritizedRR(0)
    }

    fn priority(&self) -> u8 {
        self.priority
    }
}

pub static SCHEDULER: PrioritizedRRScheduler = PrioritizedRRScheduler {
    // Time quantum (4 ms)
    interval: 4_000,
    data: Mutex::new(None),
    priority: get_priority(&SchedulerType::PrioritizedRR(0)),
};

impl PrioritizedRRScheduler {
    /// True if `task` has used up its time quantum since it was last
    /// dispatched.
    #[cfg(not(feature = "no_preempt"))]
    pub(super) fn quantum_expired(&self, task: &Task) -> bool {
        let mut node = MCSNode::new();
        let info = task.info.lock(&mut node);
        info.get_last_executed().elapsed() > Duration::from_micros(self.interval)
    }

    /// Request the rotation of the PrioritizedRR task `task_id` running on
    /// `cpu_id` if it has used up its time quantum.
    ///
    /// No task is dequeued here. If the head of the run queues has a
    /// priority that is at least that of the running task, `cpu_id` is told
    /// to examine the run queues, and `preempt::do_preemption` on that CPU
    /// decides: an equal priority is the quantum rotation, which it allows
    /// because the quantum has expired, and a higher priority is a plain
    /// preemption. A lower-priority task could not preempt the running task
    /// anyway, so the quantum of the running task is restarted instead.
    ///
    /// Returns the time after which this function must be called again for
    /// this CPU. After a request it is the quantum: the request can be
    /// overtaken by another CPU that takes the head of the run queues
    /// first, and then the rotation has to be requested again.
    ///
    /// Returns `None` if `task_id` is no longer in the task table, i.e. the
    /// task has finished. There is no time quantum to wait for then.
    ///
    /// This function must be called on the primary CPU. Clustered tasks are
    /// not visible from there. They have a higher priority than every
    /// PrioritizedRR task, so their own wake requests the preemption.
    pub fn invoke_preemption_tick(&self, cpu_id: usize, task_id: u32) -> Option<Duration> {
        let current_task = get_task(task_id)?;
        let interval = Duration::from_micros(self.interval);

        let elapsed = {
            let mut node = MCSNode::new();
            let info = current_task.info.lock(&mut node);
            info.get_last_executed().elapsed()
        };

        if elapsed <= interval {
            return Some(interval - elapsed);
        }

        // The wake paths and the dequeues hold this mutex, so neither the
        // head of the run queues nor the claim on `cpu_id` changes below.
        // A worker stores its running task with the mutex held when it
        // dequeues one, so `task_id` cannot be dispatched again on `cpu_id`
        // between the check and the request.
        let mut node = MCSNode::new();
        let mut state = GLOBAL_WAKE_GET_MUTEX.lock(&mut node);

        if get_current_task(cpu_id) != Some(task_id) {
            return Some(interval);
        }

        let current_priority = current_task.priority.value();

        match peek_next_task_priority(&state) {
            Some(head) if head >= current_priority => {
                // The claim of this CPU gets the higher priority of the two.
                // The task that made the claim stays recorded, so that it
                // requests a preemption again if it loses the claim later.
                match &mut state.claim[cpu_id] {
                    Some(claim) => claim.priority = claim.priority.max(head),
                    claim => {
                        *claim = Some(Claim {
                            priority: head,
                            claimant: None,
                        })
                    }
                }
                send_preemption_request(cpu_id);
            }
            _ if state.claim[cpu_id].is_some() => {
                // A preemption has already been requested on this CPU, but
                // it has not been handled yet. Request it again in case the
                // IPI was not handled.
                send_preemption_request(cpu_id);
            }
            _ => {
                // There is no task to rotate with. Restart the quantum so
                // that the run queues are not examined again on every tick.
                let mut node = MCSNode::new();
                let mut info = current_task.info.lock(&mut node);
                info.update_last_executed();
            }
        }

        Some(interval)
    }
}
