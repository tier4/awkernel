//! Shared affinity queue and preemption code for the clustered schedulers.
//!
//! Each task carries a [`CpuSet`] describing the CPU cores it may run on.
//! Runnable tasks are kept in a single affinity-aware priority queue
//! ([`AffinityBTreeQueue`]) per scheduler type.

use super::{ConditionalNext, Scheduler, SchedulerType, Task};
use crate::{
    scheduler::{
        get_priority, request_preemption, start_running, ClusteredKey, ClusteredTask,
        GLOBAL_WAKE_GET_MUTEX,
    },
    task::{set_current_task, PriorityInfo, PriorityValue, State, TaskInfo, MAX_TASK_PRIORITY},
};
use core::marker::PhantomData;

use affinity_btree_queue::{AffinityBTreeQueue, DEFAULT_MIN_DEGREE};
use alloc::sync::Arc;
use awkernel_lib::{
    cpu::{masked_workers, num_cpu, CpuSet, CPU_SET_WORDS},
    sync::mutex::{MCSNode, Mutex},
};
/// The run queue. Priority is `(ordering_time, wake_time)`; smaller values
/// dequeue first, and entries with fully equal keys are FIFO-ordered by the
/// queue's internal sequence number.
type ReadyQueue =
    AffinityBTreeQueue<(u64, u64), ClusteredTask<Arc<Task>>, DEFAULT_MIN_DEGREE, CPU_SET_WORDS>;

pub(super) trait ClusteredOrdering {
    const KIND: SchedulerType;

    /// Called once per wake under the task info lock. Return the real
    /// deadline and queue ordering time.
    fn ready_priority(info: &TaskInfo, wake_time: u64) -> (u64, u64);
}

pub(super) struct ClusteredScheduler<O: ClusteredOrdering> {
    // `AffinityBTreeQueue::new` is not a const fn, so the queue is lazily
    // initialized with `num_cpu()` on first use.
    data: Mutex<Option<ReadyQueue>>,
    priority: u8,
    ordering: PhantomData<fn() -> O>,
}

impl<O: ClusteredOrdering> Scheduler for ClusteredScheduler<O> {
    // Queue operations can allocate and contend. Victim selection scans at
    // most the CPUs in the affinity set.
    fn wake_task(&self, task: Arc<Task>) {
        let key = {
            let mut node_inner = MCSNode::new();
            let mut info = task.info.lock(&mut node_inner);
            let wake_time = awkernel_lib::delay::uptime();
            let (absolute_deadline, ordering_time) = O::ready_priority(&info, wake_time);

            // `PriorityInfo` cannot hold a later time. `get_next_if` and
            // `get_claimed_if` derive the priority from the key, so the key
            // is clamped too.
            let absolute_deadline = absolute_deadline.min(MAX_TASK_PRIORITY);
            let ordering_time = ordering_time.min(MAX_TASK_PRIORITY);

            task.priority
                .update_priority_info(self.priority, MAX_TASK_PRIORITY - ordering_time);
            info.update_absolute_deadline(absolute_deadline);
            (ordering_time, wake_time)
        };

        // `Tasks::spawn` is the single point that validates and normalizes the
        // set (masking to worker cores, falling back to all workers when empty).
        // Reaching here with an invalid set means that invariant was violated
        // internally, so fail loud rather than enqueue an unrunnable task.
        let cpu_set = task.cpu_set.expect("clustered task has no CPU set");
        if cpu_set.is_empty() || masked_workers(cpu_set, num_cpu()) != cpu_set {
            unreachable!("clustered scheduler: cpu_set {cpu_set:?} was not normalized by spawn");
        }

        let mut node = MCSNode::new();
        let mut state = GLOBAL_WAKE_GET_MUTEX.lock(&mut node);

        // The task always goes to the run queue, so every CPU of its set can
        // take it, and the clustered task counter and `queued_cpu_mask` see
        // it.
        let key = {
            let mut node_inner = MCSNode::new();
            let mut data = self.data.lock(&mut node_inner);
            let queue = data.get_or_insert_with(|| ReadyQueue::new(num_cpu()));
            queue
                .push(key, cpu_set, ClusteredTask::new(task.clone()))
                .expect("clustered scheduler: failed to push a task")
        };

        // The victim is the CPU of the set whose task has the lowest
        // priority, among the busy CPUs and the CPUs that hold a claim (see
        // `request_preemption`). An idle CPU in the set does not stop the
        // request: a sleeping CPU runs a queued task only after the primary
        // CPU wakes it. The cost is that the preemption can be unneeded when
        // the idle CPU would have taken the task soon.
        //
        // The key is recorded with the request, so that the victim takes
        // this task and not another task that claimed another CPU.
        request_preemption(&mut state, &task, Some(key), cpu_set.iter());

        // Every enqueue goes through this function, including the re-wakes
        // that bypass `ArcWake::wake`, so notify the primary CPU here to
        // wake an idle worker in the set.
        //
        // This is done before the mutex is released: releasing it can
        // preempt the calling task, which would delay the notification.
        awkernel_lib::cpu::wake_cpu(0);
    }

    fn get_next(&self) -> Option<Arc<Task>> {
        let cpu_id = awkernel_lib::cpu::cpu_id();

        let mut node = MCSNode::new();
        let mut data = self.data.lock(&mut node);
        let queue = (*data).as_mut()?;

        // Note: spawn removes CPU 0 from every set, so `pop_for_cpu(0)` always
        // returns `None` and the primary CPU can never dequeue a clustered
        // task.
        loop {
            let (_, _, mut entry) = queue.pop_for_cpu(cpu_id)?;

            // take() decrements the counters; entry then drops with inner == None.
            let Some(task) = entry.take() else {
                continue;
            };

            {
                let mut node = MCSNode::new();
                let mut task_info = task.info.lock(&mut node);

                if matches!(task_info.state, State::Terminated | State::Panicked) {
                    continue;
                }

                task_info.state = State::Running;
                set_current_task(cpu_id, task.id);
            }

            return Some(task);
        }
    }

    fn get_next_if(&self, pred: &dyn Fn(PriorityValue) -> bool) -> ConditionalNext {
        let cpu_id = awkernel_lib::cpu::cpu_id();

        let mut node = MCSNode::new();
        let mut data = self.data.lock(&mut node);
        let Some(queue) = (*data).as_mut() else {
            return ConditionalNext::Empty;
        };

        // Note: as in `get_next`, the primary CPU finds no task here.
        loop {
            let Some(key) = queue.peek_key_for_cpu(cpu_id) else {
                return ConditionalNext::Empty;
            };

            // The queue does not expose the task of a key. `wake_task`
            // derives both the key and `Task::priority` from the same
            // ordering time, and a queued task is not woken again, so the
            // priority of the task is recomputed from the key.
            let priority =
                PriorityInfo::combine_priority(self.priority, MAX_TASK_PRIORITY - key.priority.0);

            // The head can be a finished task. `pred` is monotonic, so a
            // rejection of it rejects the tasks behind it too.
            if !pred(priority) {
                return ConditionalNext::Rejected;
            }

            // Remove the entry by its key: this searches the queue once,
            // and the removed entry is the one `pred` accepted.
            let Some((_, _, mut entry)) = queue.remove(&key) else {
                return ConditionalNext::Empty;
            };

            // take() decrements the counters; entry then drops with inner == None.
            let Some(task) = entry.take() else {
                continue;
            };

            {
                let mut node = MCSNode::new();
                let mut task_info = task.info.lock(&mut node);

                if matches!(task_info.state, State::Terminated | State::Panicked) {
                    continue;
                }

                debug_assert_eq!(task.priority.value(), priority);
                start_running(&task, &mut task_info);
            }

            return ConditionalNext::Taken(task);
        }
    }

    fn get_claimed_if(
        &self,
        key: &ClusteredKey,
        pred: &dyn Fn(PriorityValue) -> bool,
    ) -> ConditionalNext {
        // See `get_next_if` for the priority of a key.
        let priority =
            PriorityInfo::combine_priority(self.priority, MAX_TASK_PRIORITY - key.priority.0);

        if !pred(priority) {
            return ConditionalNext::Rejected;
        }

        let mut node = MCSNode::new();
        let mut data = self.data.lock(&mut node);
        let Some(queue) = (*data).as_mut() else {
            return ConditionalNext::Empty;
        };

        // A claim is made only on a CPU of the set of the task, so the
        // calling CPU may run the entry.
        let Some((_, cpu_set, mut entry)) = queue.remove(key) else {
            return ConditionalNext::Empty;
        };
        debug_assert!(cpu_set.contains(awkernel_lib::cpu::cpu_id()));

        // take() decrements the counters; entry then drops with inner == None.
        let Some(task) = entry.take() else {
            return ConditionalNext::Empty;
        };

        let mut node = MCSNode::new();
        let mut task_info = task.info.lock(&mut node);

        if matches!(task_info.state, State::Terminated | State::Panicked) {
            return ConditionalNext::Empty;
        }

        start_running(&task, &mut task_info);
        drop(task_info);

        ConditionalNext::Taken(task)
    }

    fn scheduler_name(&self) -> SchedulerType {
        O::KIND
    }

    fn priority(&self) -> u8 {
        self.priority
    }

    fn queued_cpu_mask(&self) -> CpuSet {
        let mut node = MCSNode::new();
        let data = self.data.lock(&mut node);

        // O(1): the queue maintains the OR of all queued affinities in its
        // B-tree root.
        match &*data {
            Some(queue) => queue.affinity_mask(),
            None => CpuSet::empty(),
        }
    }
}

impl<O: ClusteredOrdering> ClusteredScheduler<O> {
    pub(super) const fn new() -> Self {
        Self {
            data: Mutex::new(None),
            priority: get_priority(&O::KIND),
            ordering: PhantomData,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::task::{get_task, spawn};

    fn check_huge_deadlines(scheduler_type: impl Fn(u64) -> SchedulerType) {
        // A clustered task needs a worker CPU, and the number of CPUs is 0 in
        // the unit tests by default.
        unsafe { awkernel_lib::cpu::set_num_cpu(2) };

        for relative_deadline in [1 << 56, u64::MAX] {
            let scheduler_type = scheduler_type(relative_deadline);
            let id = spawn("huge deadline".into(), async { Ok(()) }, scheduler_type);
            let task = get_task(id).unwrap();

            assert_eq!(
                task.priority.value(),
                PriorityInfo::combine_priority(get_priority(&scheduler_type), 0)
            );

            let mut node = MCSNode::new();
            let info = task.info.lock(&mut node);
            assert_eq!(info.get_absolute_deadline(), Some(MAX_TASK_PRIORITY));
        }
    }

    #[cfg(feature = "sched_edf")]
    #[test]
    fn huge_edf_deadlines_are_clamped() {
        check_huge_deadlines(|deadline| SchedulerType::EDF(deadline, CpuSet::all()));
    }

    #[cfg(feature = "sched_llft")]
    #[test]
    fn huge_llft_deadlines_are_clamped() {
        check_huge_deadlines(|deadline| SchedulerType::LLFT(deadline, CpuSet::all()));
    }
}
