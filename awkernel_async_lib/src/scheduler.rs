//! Define types and trait for the Awkernel scheduler.
//! This module contains `SleepingTasks` for sleeping.

use core::sync::atomic::Ordering;
use core::time::Duration;

use crate::{
    task::{
        clear_preemption_request, get_current_task, get_scheduler_type_by_task_id, get_task,
        get_task_running, set_current_task, set_need_preemption, PriorityValue, State, Task,
        TaskInfo, NUM_TASK_IN_QUEUE,
    },
    time::Instant,
};
use alloc::sync::Arc;
use awkernel_lib::{
    cpu::{num_cpu, CpuSet, NUM_MAX_CPU},
    priority_queue::PriorityQueue,
    sync::mutex::{MCSNode, Mutex},
    verified::delta_list::DeltaList,
};

#[cfg(not(feature = "std"))]
use alloc::boxed::Box;

mod clustered;
mod edf;
mod llft;
pub(super) mod panicked;
mod prioritized_fifo;
mod prioritized_rr;

static SLEEPING: Mutex<SleepingTasks> = Mutex::new(SleepingTasks::new());

/// Type of scheduler.
/// `u8` is the priority of priority based schedulers.
/// 0 is the lowest priority and 31 is the highest priority.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SchedulerType {
    /// Earliest Deadline First (EDF): `(relative_deadline, cpu_set)`.
    ///
    /// `cpu_set` is the set of cores the task may run on. It is normalized at
    /// spawn time: CPU 0 (the primary core) and any out-of-range bits are
    /// removed. If normalization leaves the set empty — e.g. an empty set, or
    /// one naming only CPU 0 or out-of-range cores — the task is **not**
    /// rejected; it falls back to all worker cores (`1..num_cpu()`) with a
    /// warning.
    ///
    /// `CpuSet::all()` gives global EDF, and a one-core set gives
    /// partitioned EDF.
    EDF(u64, CpuSet),
    /// Least Latest Finish Time (LLFT): `(relative_deadline, cpu_set)`.
    ///
    /// DAG tasks are ordered by their estimated latest finish; standalone
    /// tasks use their relative deadline in microseconds. Affinity is
    /// normalized in the same way as for EDF.
    LLFT(u64, CpuSet),
    PrioritizedFIFO(u8),
    PrioritizedRR(u8),
    Panicked,
}

impl SchedulerType {
    pub const fn equals(&self, other: &Self) -> bool {
        matches!(
            (self, other),
            (SchedulerType::EDF(_, _), SchedulerType::EDF(_, _))
                | (SchedulerType::LLFT(_, _), SchedulerType::LLFT(_, _))
                | (
                    SchedulerType::PrioritizedFIFO(_),
                    SchedulerType::PrioritizedFIFO(_)
                )
                | (
                    SchedulerType::PrioritizedRR(_),
                    SchedulerType::PrioritizedRR(_)
                )
                | (SchedulerType::Panicked, SchedulerType::Panicked)
        )
    }

    /// Return the CPU affinity set for a clustered scheduler.
    ///
    /// Returns `Some(set)` where `set` is the set of CPU cores (`1..num_cpu()`) the task
    /// may run on. Returns `None` for all other scheduler variants.
    pub const fn cpu_set(&self) -> Option<CpuSet> {
        match self {
            SchedulerType::EDF(_, set) | SchedulerType::LLFT(_, set) => Some(*set),
            _ => None,
        }
    }

    /// True if this is a clustered scheduler, i.e. one whose tasks carry a
    /// CPU affinity set. Update this function when adding a new clustered
    /// scheduler; it is the single source of truth for the clustered prefix
    /// of `PRIORITY_LIST`.
    pub const fn is_clustered(&self) -> bool {
        matches!(self, SchedulerType::EDF(_, _) | SchedulerType::LLFT(_, _))
    }
}

/// # Priority
///
/// `priority()` returns the priority of the scheduler for preemption.
///
/// - The highest priority.
///   - EDF scheduler.
/// - The second highest priority.
///   - LLFT scheduler.
/// - The third highest priority.
///   - Prioritized FIFO scheduler.
/// - The fourth highest priority.
///   - Prioritized Round-Robin scheduler.
/// - The lowest priority.
///   - Panicked scheduler.
static PRIORITY_LIST: [SchedulerType; 5] = [
    SchedulerType::EDF(0, CpuSet::empty()),
    SchedulerType::LLFT(0, CpuSet::empty()),
    SchedulerType::PrioritizedFIFO(0),
    SchedulerType::PrioritizedRR(0),
    SchedulerType::Panicked,
];

/// Return the number of clustered schedulers in `PRIORITY_LIST`.
const fn get_num_clustered_schedulers() -> usize {
    let mut count = 0;
    while count < PRIORITY_LIST.len() {
        if PRIORITY_LIST[count].is_clustered() {
            count += 1;
        } else {
            break;
        }
    }
    count
}

// `get_next_task` relies on the clustered schedulers forming a strict prefix
// of `PRIORITY_LIST`. Reject any reorder at compile time.
const _: () = {
    let mut i = get_num_clustered_schedulers();
    while i < PRIORITY_LIST.len() {
        assert!(
            !PRIORITY_LIST[i].is_clustered(),
            "clustered schedulers must form a strict prefix of PRIORITY_LIST"
        );
        i += 1;
    }
};

/// When false, no scheduler requests preemption, and `wake_task` only enqueues the woken task.
/// `no_preempt` compiles out the IPI handler that performs the preemption.
pub(crate) const PREEMPTION_ENABLED: bool = cfg!(not(feature = "no_preempt"));

/// The state shared by `wake_task` and `get_next` of all schedulers.
pub(crate) struct SchedState {
    /// `claim[cpu]` is the highest priority among the tasks for which a
    /// preemption was requested on `cpu` and not handled yet.
    ///
    /// A woken task always goes to its run queue, and the preemption IPI
    /// only tells the CPU to examine the run queues again. The claim makes
    /// consecutive wakes choose different CPUs: a CPU counts as running a
    /// task of the claimed priority until it handles the request.
    ///
    /// A claim is cleared when the CPU chooses its task again with
    /// `GLOBAL_WAKE_GET_MUTEX` held, i.e. in `get_next_task()` and
    /// `get_next_task_if()`. The CPU then examines the whole run queues and
    /// not the task that made the claim, so a claim can be stale (another
    /// CPU took that task first) without a task being missed.
    claim: [Option<PriorityValue>; NUM_MAX_CPU],
}

/// For exclusion execution of `wake_task` and `get_next` across all schedulers.
/// In order to resolve priority inversion in multiple priority-based schedulers,
/// the decision to preempt, dequeuing, enqueuing, and updating of RUNNING must be executed exclusively.
static GLOBAL_WAKE_GET_MUTEX: Mutex<SchedState> = Mutex::new(SchedState {
    claim: [None; NUM_MAX_CPU],
});

/// Request a preemption for `task`, which the caller has just pushed to its
/// run queue, if it must preempt a running task.
///
/// The victim is the CPU among `cpus` whose task has the lowest priority,
/// where a CPU with a pending request counts as running a task of the
/// claimed priority (see [`SchedState`]). Idle CPUs are skipped: an idle
/// CPU takes the task from the run queue by itself, and the request is sent
/// anyway because a sleeping CPU is woken only through the primary CPU.
/// Whichever CPU is first takes the task, and the other one finds nothing
/// to do.
///
/// `task` stays in the run queue. The victim dequeues the head of the run
/// queues in `get_next_task_if()` if that task preempts its running task at
/// that time.
fn request_preemption(state: &mut SchedState, task: &Task, cpus: impl Iterator<Item = usize>) {
    if !PREEMPTION_ENABLED {
        return;
    }

    let priority = task.priority.value();

    // (CPU ID, ID of the running task, effective priority)
    let mut victim: Option<(usize, u32, PriorityValue)> = None;

    for cpu_id in cpus {
        let running_id = get_task_running(cpu_id).task_id;

        // If the task has already been running, preempt is not required.
        if running_id == task.id {
            return;
        }

        if running_id == 0 {
            continue;
        }

        // A running task that is missing from the task table finished after
        // the read above, so this CPU counts as idle too.
        let Some(running) = get_task(running_id) else {
            continue;
        };

        let mut effective = running.priority.value();
        if let Some(claimed) = state.claim[cpu_id] {
            effective = effective.max(claimed);
        }

        match victim {
            Some((_, _, lowest)) if effective >= lowest => (),
            _ => victim = Some((cpu_id, running_id, effective)),
        }
    }

    let Some((victim_cpu, running_id, effective)) = victim else {
        return;
    };

    // Only a strictly higher priority (scheduler priority, then task
    // priority; see `PriorityInfo`) preempts. Within a priority level the
    // schedulers are FIFO (PrioritizedFIFO, EDF on equal deadlines) or
    // rotate by their own time quantum (PrioritizedRR), so a task woken
    // while an equal-priority task is running waits in the run queue
    // instead of displacing it. The quantum rotation is requested by
    // `PrioritizedRRScheduler::invoke_preemption_tick`.
    if priority > effective {
        state.claim[victim_cpu] = Some(priority);
        send_preemption_request(victim_cpu, running_id);
    }
}

/// Tell `cpu_id`, which runs `running_id`, to examine the run queues again.
fn send_preemption_request(cpu_id: usize, running_id: u32) {
    let preempt_irq = awkernel_lib::interrupt::get_preempt_irq();
    set_need_preemption(running_id, cpu_id);
    awkernel_lib::interrupt::send_ipi(preempt_irq, cpu_id as u32);
}

/// # Implementing a clustered scheduler
///
/// A clustered scheduler keeps tasks that may run only on a subset of CPUs.
/// Use [`clustered::ClusteredScheduler`] to share the affinity-aware queue,
/// clustered-task accounting, and queued CPU mask implementation. Implement
/// [`clustered::ClusteredOrdering`] to identify the scheduler type and define
/// how ready tasks are ordered.
///
/// The scheduler type must still be placed in the clustered prefix of
/// `PRIORITY_LIST` and matched by [`SchedulerType::is_clustered`]. The prefix
/// requirement is checked at compile time.
pub(crate) trait Scheduler {
    /// Enqueue an executable task.
    /// The enqueued task will be taken by `get_next()`.
    fn wake_task(&self, task: Arc<Task>);

    /// Get the next executable task.
    /// The dequeued task is marked as running on the calling CPU.
    fn get_next(&self) -> Option<Arc<Task>>;

    /// Dequeue the task at the head of the run queue for the calling CPU,
    /// but only if `pred` accepts the priority of that task. A rejected task
    /// stays at the head of the run queue. As `get_next()` does, the
    /// dequeued task is marked as running on the calling CPU.
    ///
    /// The check and the dequeue must be done without releasing the lock of
    /// the run queue, so that the dequeued task is the one `pred` accepted.
    ///
    /// `pred` must be monotonic: if it rejects a priority, it rejects every
    /// lower priority too. An implementation may therefore call it for a
    /// finished task that is still at the head of the run queue.
    ///
    /// A scheduler whose tasks must never be taken that way returns
    /// [`ConditionalNext::Empty`].
    fn get_next_if(&self, pred: &dyn Fn(PriorityValue) -> bool) -> ConditionalNext;

    /// Get the scheduler name.
    fn scheduler_name(&self) -> SchedulerType;

    #[allow(dead_code)] // TODO: to be removed
    fn priority(&self) -> u8;

    /// The set of CPUs that have at least one queued task eligible to run on
    /// them. Non-clustered schedulers use the default (empty) implementation;
    /// clustered schedulers must override it.
    fn queued_cpu_mask(&self) -> CpuSet {
        CpuSet::empty()
    }
}

/// Return the union of [`Scheduler::queued_cpu_mask`] over all clustered
/// schedulers: the exact set of CPUs for which a clustered task is queued.
pub(crate) fn clustered_queued_cpu_mask() -> CpuSet {
    let mut mask = CpuSet::empty();
    for scheduler_type in &PRIORITY_LIST[..get_num_clustered_schedulers()] {
        mask = mask.union(get_scheduler(scheduler_type).queued_cpu_mask());
    }
    mask
}

/// Get the next executable task.
#[inline]
pub(crate) fn get_next_task() -> Option<Arc<Task>> {
    let mut node = MCSNode::new();
    let mut state = GLOBAL_WAKE_GET_MUTEX.lock(&mut node);

    // This CPU takes the best task of the run queues now, so a preemption
    // requested on it has nothing left to do.
    withdraw_preemption_request(&mut state, awkernel_lib::cpu::cpu_id());

    let num_clustered_tasks = crate::task::NUM_CLUSTERED_TASKS_IN_QUEUE.load(Ordering::Relaxed);

    // The counter is global: it may be non-zero even when no queued clustered
    // task is runnable on this CPU. That is fine because the run queues fail
    // fast (`pop_for_cpu` checks the root affinity mask in O(1)).
    if num_clustered_tasks > 0 {
        let task = PRIORITY_LIST[..get_num_clustered_schedulers()]
            .iter()
            .find_map(|scheduler_type| get_scheduler(scheduler_type).get_next());

        // The counter is decremented by the ClusteredTask::take() call inside
        // get_next() (Drop is a no-op once take() has run).
        if task.is_some() {
            return task;
        }
    }

    // Skip the clustered prefix: it was either just tried above and returned
    // None (the queue state cannot change in between because both `wake_task`
    // and `get_next_task` hold `GLOBAL_WAKE_GET_MUTEX`), or the counter was 0
    // and its queues are empty.
    PRIORITY_LIST[get_num_clustered_schedulers()..]
        .iter()
        .find_map(|scheduler_type| get_scheduler(scheduler_type).get_next())
}

/// The result of [`Scheduler::get_next_if`].
#[cfg_attr(feature = "no_preempt", allow(dead_code))]
pub(crate) enum ConditionalNext {
    /// The run queue has no executable task.
    Empty,

    /// The head of the run queue was rejected and is left in the queue.
    Rejected,

    /// The head of the run queue was accepted and dequeued.
    Taken(Arc<Task>),
}

/// Withdraw the preemption request on `cpu_id`, which chooses its task
/// again with `GLOBAL_WAKE_GET_MUTEX` held.
fn withdraw_preemption_request(state: &mut SchedState, cpu_id: usize) {
    state.claim[cpu_id] = None;
    clear_preemption_request(cpu_id);
}

/// Withdraw the preemption request on the calling CPU without taking a task.
#[cfg(not(feature = "no_preempt"))]
pub(crate) fn cancel_preemption_request() {
    let mut node = MCSNode::new();
    let mut state = GLOBAL_WAKE_GET_MUTEX.lock(&mut node);
    withdraw_preemption_request(&mut state, awkernel_lib::cpu::cpu_id());
}

/// Dequeue the next executable task for the calling CPU only if `pred`
/// accepts its priority. This handles a preemption request on the calling
/// CPU, and the request is withdrawn.
///
/// This examines the head of the run queues in the order of the priorities
/// of the schedulers, except that panicked tasks are never taken. If `pred`
/// rejects it, the run queues are left untouched, so the task keeps its
/// position in the queue, and `None` is returned.
///
/// The dequeued task is marked as running on the calling CPU, and its time
/// quantum is started, before `GLOBAL_WAKE_GET_MUTEX` is released.
///
/// `pred` must be monotonic (see [`Scheduler::get_next_if`]). It is called
/// with `GLOBAL_WAKE_GET_MUTEX` and the lock of the run queue held.
#[cfg(not(feature = "no_preempt"))]
pub(crate) fn get_next_task_if(pred: impl Fn(PriorityValue) -> bool) -> Option<Arc<Task>> {
    let mut node = MCSNode::new();
    let mut state = GLOBAL_WAKE_GET_MUTEX.lock(&mut node);

    withdraw_preemption_request(&mut state, awkernel_lib::cpu::cpu_id());

    for scheduler_type in &PRIORITY_LIST {
        match get_scheduler(scheduler_type).get_next_if(&pred) {
            ConditionalNext::Empty => (),
            ConditionalNext::Rejected => return None,
            ConditionalNext::Taken(task) => return Some(task),
        }
    }

    None
}

/// True if `task` is a PrioritizedRR task that has used up its time quantum.
#[cfg(not(feature = "no_preempt"))]
pub(crate) fn rr_quantum_expired(task: &Task) -> bool {
    matches!(task.scheduler_name(), SchedulerType::PrioritizedRR(_))
        && prioritized_rr::SCHEDULER.quantum_expired(task)
}

/// Return the priority of the task that `get_next_task()` would return on
/// the calling CPU, without dequeuing it. Panicked tasks are ignored.
///
/// `GLOBAL_WAKE_GET_MUTEX` must be held by the caller, which `_state`
/// witnesses.
fn peek_next_task_priority(_state: &SchedState) -> Option<PriorityValue> {
    let head = core::cell::Cell::new(None);

    // A predicate that rejects everything leaves the run queues untouched
    // and reports the priority of the first head it is asked about.
    let record = |priority| {
        head.set(Some(priority));
        false
    };

    for scheduler_type in &PRIORITY_LIST {
        match get_scheduler(scheduler_type).get_next_if(&record) {
            ConditionalNext::Empty => (),
            ConditionalNext::Rejected | ConditionalNext::Taken(_) => break,
        }
    }

    head.get()
}

/// Mark `task`, which has just been dequeued by `Scheduler::get_next_if`, as
/// running on the calling CPU. `task_info` is the locked information of
/// `task`, and the task must not be finished.
///
/// The time quantum is started here too: the task does not pass through
/// `Scheduler::get_next()`, and `run_main` updates the time only after the
/// task has become visible as the running task. A stale time would let the
/// PrioritizedRR quantum rotate the task out before it runs.
fn start_running(task: &Task, task_info: &mut TaskInfo) {
    if task_info.state == State::Preempted {
        task_info.need_preemption = false;
    }
    task_info.state = State::Running;
    task_info.update_last_executed();
    set_current_task(awkernel_lib::cpu::cpu_id(), task.id);
}

/// The body of [`Scheduler::get_next_if`] for the schedulers whose run queue
/// is a [`PriorityQueue`]. `task_of` returns the task of a queue entry.
///
/// Finished tasks at the head of the queue are discarded as `get_next()`
/// does. The lock of the run queue must be held by the caller.
fn take_head_if<T>(
    queue: &mut PriorityQueue<T>,
    task_of: impl Fn(&T) -> &Arc<Task>,
    pred: &dyn Fn(PriorityValue) -> bool,
) -> ConditionalNext {
    loop {
        let Some(task) = queue.peek().map(|entry| task_of(entry).clone()) else {
            return ConditionalNext::Empty;
        };

        let mut node = MCSNode::new();
        let mut task_info = task.info.lock(&mut node);

        if matches!(task_info.state, State::Terminated | State::Panicked) {
            drop(task_info);
            queue.pop();
            NUM_TASK_IN_QUEUE.fetch_sub(1, Ordering::Relaxed);
            continue;
        }

        if !pred(task.priority.value()) {
            return ConditionalNext::Rejected;
        }

        queue.pop();
        NUM_TASK_IN_QUEUE.fetch_sub(1, Ordering::Relaxed);

        start_running(&task, &mut task_info);

        drop(task_info);
        return ConditionalNext::Taken(task);
    }
}

/// Get a scheduler.
///
/// Takes `&SchedulerType` so the caller does not copy the full payload (the
/// embedded `CpuSet` makes `SchedulerType` large); only the discriminant is
/// matched.
pub(crate) fn get_scheduler(sched_type: &SchedulerType) -> &'static dyn Scheduler {
    match sched_type {
        SchedulerType::PrioritizedFIFO(_) => &prioritized_fifo::SCHEDULER,
        SchedulerType::PrioritizedRR(_) => &prioritized_rr::SCHEDULER,
        SchedulerType::EDF(_, _) => &edf::SCHEDULER,
        SchedulerType::LLFT(_, _) => &llft::SCHEDULER,
        SchedulerType::Panicked => &panicked::SCHEDULER,
    }
}

pub const fn get_priority(sched_type: &SchedulerType) -> u8 {
    let mut index = 0;
    while index < PRIORITY_LIST.len() {
        if PRIORITY_LIST[index].equals(sched_type) {
            return (PRIORITY_LIST.len() - 1 - index) as u8;
        }
        index += 1;
    }
    panic!("Scheduler type not registered in PRIORITY_LIST or equals()")
}

/// RAII wrapper representing one slot in `NUM_CLUSTERED_TASKS_IN_QUEUE`.
///
/// Constructing a `ClusteredTask` increments the counter. The counter is
/// decremented exactly once — either via [`take`] (explicit ownership
/// transfer) or via `Drop` (e.g. when a terminated task is discarded). If
/// `take` has already been called, `Drop` is a no-op.
///
/// [`take`]: ClusteredTask::take
pub(crate) struct ClusteredTask<T> {
    inner: Option<T>,
}

impl<T> ClusteredTask<T> {
    pub(crate) fn new(inner: T) -> Self {
        crate::task::NUM_CLUSTERED_TASKS_IN_QUEUE.fetch_add(1, Ordering::Relaxed);
        Self { inner: Some(inner) }
    }

    /// Take the inner value and decrement the counter.
    ///
    /// Returns `None` if the value has already been taken.
    /// After this call `Drop` will be a no-op.
    pub(crate) fn take(&mut self) -> Option<T> {
        let val = self.inner.take();
        if val.is_some() {
            crate::task::NUM_CLUSTERED_TASKS_IN_QUEUE.fetch_sub(1, Ordering::Relaxed);
        }
        val
    }
}

impl<T> Drop for ClusteredTask<T> {
    fn drop(&mut self) {
        // Decrement only if take() has not been called yet.
        if self.inner.is_some() {
            crate::task::NUM_CLUSTERED_TASKS_IN_QUEUE.fetch_sub(1, Ordering::Relaxed);
        }
    }
}

/// Maintain sleeping tasks by a delta list.
struct SleepingTasks {
    delta_list: DeltaList<Box<dyn FnOnce() + Send>>,
    base_time: Instant,
}

impl SleepingTasks {
    const fn new() -> Self {
        Self {
            delta_list: DeltaList::Nil,
            base_time: Instant::zero(),
        }
    }

    /// `dur` is a Duration.
    fn sleep_task(&mut self, handler: Box<dyn FnOnce() + Send>, mut dur: Duration) {
        if self.delta_list.is_empty() {
            self.base_time = Instant::now();
        } else {
            let diff = self.base_time.elapsed();
            dur += diff;
        }

        self.delta_list.insert(dur.as_nanos() as u64, handler);
    }

    /// Sleep until `next` (no relative duration).
    fn sleep_until_task(&mut self, handler: Box<dyn FnOnce() + Send>, next: Instant) {
        if self.delta_list.is_empty() {
            self.base_time = Instant::now();
        }
        let dur = next - self.base_time;

        self.delta_list.insert(dur.as_nanos() as u64, handler);
    }

    /// Wake tasks up.
    fn wake_task(&mut self) {
        while let Some((dur, _)) = self.delta_list.front() {
            let dur = Duration::from_nanos(dur);
            let elapsed = self.base_time.elapsed();

            if dur <= elapsed {
                // Timed out.
                if let DeltaList::Cons(data) = self.delta_list.pop().unwrap() {
                    let (_, handler, _) = data.into_inner();
                    handler(); // Invoke a handler.

                    self.base_time += dur;
                }
            } else {
                break;
            }
        }
    }

    /// Get the duration of between the current time and the time of the head.
    fn time_to_wait(&self) -> Option<Duration> {
        let (dur, _) = self.delta_list.front()?;
        let elapsed = self.base_time.elapsed().as_nanos() as u64;

        if elapsed >= dur {
            Some(Duration::from_nanos(0))
        } else {
            Some(Duration::from_nanos(dur - elapsed))
        }
    }
}

/// After `dur` time, `sleep_handler` will be invoked.
/// `dur` is microseconds.
pub(crate) fn sleep_task(sleep_handler: Box<dyn FnOnce() + Send>, dur: Duration) {
    {
        let mut node = MCSNode::new();
        let mut guard = SLEEPING.lock(&mut node);
        guard.sleep_task(sleep_handler, dur);
    }

    awkernel_lib::cpu::wake_cpu(0);
}

/// After reaching `next` time, `sleep_until_handler` will be invoked.
pub(crate) fn sleep_until_task(sleep_handler: Box<dyn FnOnce() + Send>, next: Instant) {
    {
        let mut node = MCSNode::new();
        let mut guard = SLEEPING.lock(&mut node);
        guard.sleep_until_task(sleep_handler, next);
    }

    awkernel_lib::cpu::wake_cpu(0);
}

/// Wake executable tasks up.
/// Waked tasks will be enqueued to their scheduler's queue.
///
/// This function should be called from only Awkernel.
/// So, do not call this from userland.
///
/// # Return Value
///
/// If there are sleeping tasks, this function returns the duration to wait.
/// If there are no sleeping tasks, this function returns `None`.
pub fn wake_task() -> Option<Duration> {
    // Check whether each running task exceeds the time quantum.
    let mut quantum_wait: Option<Duration> = None;

    if PREEMPTION_ENABLED {
        for cpu_id in 1..num_cpu() {
            if let Some(task_id) = get_current_task(cpu_id) {
                if let Some(SchedulerType::PrioritizedRR(_)) =
                    get_scheduler_type_by_task_id(task_id)
                {
                    let wait = prioritized_rr::SCHEDULER.invoke_preemption_tick(cpu_id, task_id);
                    quantum_wait = match (quantum_wait, wait) {
                        (Some(a), Some(b)) => Some(a.min(b)),
                        (a, b) => a.or(b),
                    };
                }
            }
        }
    }

    let mut node = MCSNode::new();
    let mut guard = SLEEPING.lock(&mut node);
    guard.wake_task();

    // A queued task may be waiting for a time quantum to expire. Nothing
    // else wakes the primary CPU at that time, so do not sleep beyond it.
    // If no task is queued, the next enqueue wakes the primary CPU.
    //
    // This is checked after `guard.wake_task()`: a sleep handler enqueues
    // its task on this CPU, and `wake_cpu(0)` does nothing here, so such a
    // task must be counted now.
    if NUM_TASK_IN_QUEUE.load(Ordering::Relaxed) == 0 {
        quantum_wait = None;
    }

    match (guard.time_to_wait(), quantum_wait) {
        (Some(a), Some(b)) => Some(a.min(b)),
        (a, b) => a.or(b),
    }
}
