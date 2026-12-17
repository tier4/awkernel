//! Define types and trait for the Awkernel scheduler.
//! This module contains `SleepingTasks` for sleeping.
//!
//! Each scheduler is compiled only if its cargo feature `sched_*` is enabled.
//! A disabled scheduler has no variant in [`SchedulerType`], so using it is a
//! compile error. The scheduler of panicked tasks is always compiled.

use core::sync::atomic::Ordering;
use core::time::Duration;

use crate::{
    task::{
        clear_preemption_request, get_task, get_task_running, set_current_task,
        set_need_preemption, PriorityValue, State, Task, TaskInfo, NUM_TASK_IN_QUEUE,
    },
    time::Instant,
};
use alloc::sync::Arc;
use awkernel_lib::{
    cpu::{num_cpu, CpuSet, NUM_MAX_CPU},
    priority_queue::HIGHEST_PRIORITY,
    sync::mutex::{MCSNode, Mutex},
    verified::delta_list::DeltaList,
};

#[cfg(not(feature = "std"))]
use alloc::boxed::Box;

#[cfg(any(feature = "sched_edf", feature = "sched_llft"))]
mod clustered;
#[cfg(feature = "sched_edf")]
mod edf;
#[cfg(feature = "sched_gedf")]
mod gedf;
#[cfg(feature = "sched_llft")]
mod llft;
pub(super) mod panicked;
#[cfg(feature = "sched_prioritized_fifo")]
mod prioritized_fifo;
#[cfg(feature = "sched_prioritized_rr")]
mod prioritized_rr;

#[cfg(not(any(
    feature = "sched_edf",
    feature = "sched_llft",
    feature = "sched_gedf",
    feature = "sched_prioritized_fifo",
    feature = "sched_prioritized_rr"
)))]
compile_error!(
    "No scheduler is enabled. Enable at least one `sched_*` feature of awkernel_async_lib, or `sched_all`."
);

static SLEEPING: Mutex<SleepingTasks> = Mutex::new(SleepingTasks::new());

/// Type of scheduler.
/// `u8` is the priority of priority based schedulers.
/// 0 is the lowest priority and 31 is the highest priority.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SchedulerType {
    #[cfg(feature = "sched_edf")]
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
    #[cfg(feature = "sched_llft")]
    /// Least Latest Finish Time (LLFT): `(relative_deadline, cpu_set)`.
    ///
    /// DAG tasks are ordered by their estimated latest finish; standalone
    /// tasks use their relative deadline in microseconds. Affinity is
    /// normalized in the same way as for EDF.
    LLFT(u64, CpuSet),
    #[cfg(feature = "sched_gedf")]
    /// Global Earliest Deadline First (GEDF): `relative_deadline`.
    ///
    /// Every worker core may run the task. It orders tasks as
    /// `EDF(relative_deadline, CpuSet::all())` does, but it has its own run
    /// queue without CPU affinity, and a lower scheduler priority.
    GEDF(u64),
    #[cfg(feature = "sched_prioritized_fifo")]
    PrioritizedFIFO(u8),
    #[cfg(feature = "sched_prioritized_rr")]
    PrioritizedRR(u8),
    Panicked,
}

impl SchedulerType {
    pub const fn equals(&self, other: &Self) -> bool {
        match self {
            #[cfg(feature = "sched_edf")]
            SchedulerType::EDF(_, _) => matches!(other, SchedulerType::EDF(_, _)),
            #[cfg(feature = "sched_llft")]
            SchedulerType::LLFT(_, _) => matches!(other, SchedulerType::LLFT(_, _)),
            #[cfg(feature = "sched_gedf")]
            SchedulerType::GEDF(_) => matches!(other, SchedulerType::GEDF(_)),
            #[cfg(feature = "sched_prioritized_fifo")]
            SchedulerType::PrioritizedFIFO(_) => matches!(other, SchedulerType::PrioritizedFIFO(_)),
            #[cfg(feature = "sched_prioritized_rr")]
            SchedulerType::PrioritizedRR(_) => matches!(other, SchedulerType::PrioritizedRR(_)),
            SchedulerType::Panicked => matches!(other, SchedulerType::Panicked),
        }
    }

    /// Return the scheduler of the main task, which runs the userland.
    ///
    /// It is PrioritizedFIFO with the priority 31, the highest, by default,
    /// because the main task only starts the applications and then finishes.
    /// These environment variables change it at build time.
    ///
    /// - `AWKERNEL_SYSTEM_SCHED`: the name of the scheduler, i.e. the name of
    ///   its cargo feature without `sched_`. The services use it too.
    /// - `AWKERNEL_MAIN_PRIORITY`: the priority from 0 (lowest) to 31
    ///   (highest). The deadline-based schedulers have no fixed priority, so
    ///   they use a relative deadline of `(32 - priority) * 100` ms.
    ///
    /// The priority is compared only within the same scheduler. Between
    /// schedulers, the order of `PRIORITY_LIST` decides:
    ///
    /// - With `gedf`, `edf`, or `llft`, the main task and the services precede
    ///   every PrioritizedFIFO and PrioritizedRR task, whatever
    ///   `AWKERNEL_SERVICE_PRIORITY` is. Among the tasks of the same scheduler,
    ///   the deadline decides, so a job of an application with an earlier
    ///   deadline precedes the main task even if `AWKERNEL_MAIN_PRIORITY` is 31.
    /// - With `prioritized_rr`, every PrioritizedFIFO task precedes the main
    ///   task and the services, whatever their priorities are.
    ///
    /// The variables are evaluated when this crate is built. The build fails if
    /// one of them is invalid, or the scheduler is not enabled. Therefore,
    /// `AWKERNEL_SYSTEM_SCHED` is required if PrioritizedFIFO is disabled.
    pub const fn system_main() -> Self {
        const {
            system_scheduler(
                option_env!("AWKERNEL_SYSTEM_SCHED"),
                option_env!("AWKERNEL_MAIN_PRIORITY"),
                DEFAULT_MAIN_PRIORITY,
            )
        }
    }

    /// Return the scheduler of the services, including the shell.
    ///
    /// This is the same as [`SchedulerType::system_main`], but the priority is
    /// 16 by default, and `AWKERNEL_SERVICE_PRIORITY` sets it.
    pub const fn system_service() -> Self {
        const {
            system_scheduler(
                option_env!("AWKERNEL_SYSTEM_SCHED"),
                option_env!("AWKERNEL_SERVICE_PRIORITY"),
                DEFAULT_SERVICE_PRIORITY,
            )
        }
    }

    /// Return the priority of a fixed-priority scheduler, i.e. PrioritizedFIFO
    /// or PrioritizedRR. Returns `None` for all other scheduler variants.
    pub(crate) const fn fixed_priority(&self) -> Option<u8> {
        match self {
            #[cfg(feature = "sched_prioritized_fifo")]
            SchedulerType::PrioritizedFIFO(priority) => Some(*priority),
            #[cfg(feature = "sched_prioritized_rr")]
            SchedulerType::PrioritizedRR(priority) => Some(*priority),
            _ => None,
        }
    }

    /// Return the CPU affinity set for a clustered scheduler.
    ///
    /// Returns `Some(set)` where `set` is the set of CPU cores (`1..num_cpu()`) the task
    /// may run on. Returns `None` for all other scheduler variants.
    ///
    /// Update this function and `with_cpu_set` when adding a new clustered
    /// scheduler; this is the single source of truth for `is_clustered`.
    pub const fn cpu_set(&self) -> Option<CpuSet> {
        match self {
            #[cfg(feature = "sched_edf")]
            SchedulerType::EDF(_, set) => Some(*set),
            #[cfg(feature = "sched_llft")]
            SchedulerType::LLFT(_, set) => Some(*set),
            _ => None,
        }
    }

    /// Replace the CPU affinity set of a clustered scheduler. The other
    /// scheduler variants are returned as they are.
    #[cfg_attr(
        not(any(feature = "sched_edf", feature = "sched_llft")),
        allow(unused_variables)
    )]
    pub(crate) const fn with_cpu_set(self, cpu_set: CpuSet) -> Self {
        match self {
            #[cfg(feature = "sched_edf")]
            SchedulerType::EDF(deadline, _) => SchedulerType::EDF(deadline, cpu_set),
            #[cfg(feature = "sched_llft")]
            SchedulerType::LLFT(deadline, _) => SchedulerType::LLFT(deadline, cpu_set),
            other => other,
        }
    }

    /// True if this is a clustered scheduler, i.e. one whose tasks carry a
    /// CPU affinity set. The clustered schedulers form the prefix of
    /// `PRIORITY_LIST`.
    pub const fn is_clustered(&self) -> bool {
        self.cpu_set().is_some()
    }
}

/// The default priority of the main task.
const DEFAULT_MAIN_PRIORITY: u8 = HIGHEST_PRIORITY;

/// The default priority of the services. It is in the middle, so that an
/// application can choose a higher or a lower one.
const DEFAULT_SERVICE_PRIORITY: u8 = 16;

/// Return the scheduler `name` with `priority`. Both are the values of the
/// environment variables, and an empty one counts as unset. An unset
/// `priority` is `default_priority`.
///
/// # Panics
///
/// Panics if a value is invalid, or the scheduler is not enabled. This is
/// called in a constant, so that the build fails instead.
const fn system_scheduler(
    name: Option<&str>,
    priority: Option<&str>,
    default_priority: u8,
) -> SchedulerType {
    let priority = match priority {
        None => default_priority,
        Some(priority) if priority.is_empty() => default_priority,
        Some(priority) => match u8::from_str_radix(priority, 10) {
            Ok(priority) if priority <= HIGHEST_PRIORITY => priority,
            _ => panic!(
                "MAIN_PRIORITY and SERVICE_PRIORITY (AWKERNEL_*_PRIORITY) must be between 0 and 31."
            ),
        },
    };

    let name = match name {
        Some(name) if !name.is_empty() => name,
        _ => {
            if cfg!(not(feature = "sched_prioritized_fifo")) {
                panic!(
                    "PrioritizedFIFO, the default scheduler of the main task and the services, is not enabled. Set SYSTEM_SCHED (AWKERNEL_SYSTEM_SCHED) to an enabled scheduler."
                );
            }
            "prioritized_fifo"
        }
    };

    match name.as_bytes() {
        #[cfg(feature = "sched_prioritized_fifo")]
        b"prioritized_fifo" => SchedulerType::PrioritizedFIFO(priority),
        #[cfg(feature = "sched_prioritized_rr")]
        b"prioritized_rr" => SchedulerType::PrioritizedRR(priority),
        #[cfg(feature = "sched_gedf")]
        b"gedf" => SchedulerType::GEDF(system_relative_deadline(priority)),
        #[cfg(feature = "sched_edf")]
        b"edf" => SchedulerType::EDF(system_relative_deadline(priority), CpuSet::all()),
        #[cfg(feature = "sched_llft")]
        b"llft" => SchedulerType::LLFT(system_relative_deadline(priority), CpuSet::all()),
        _ => panic!(
            "SYSTEM_SCHED (AWKERNEL_SYSTEM_SCHED) must be an enabled scheduler: edf, llft, gedf, prioritized_fifo, or prioritized_rr."
        ),
    }
}

/// The relative deadline in microseconds that `system_scheduler` uses for
/// `priority`.
///
/// # Panics
///
/// Panics on 32-bit targets. `PriorityInfo` has only 24 bits for the priority
/// of a task there, which cannot hold an absolute deadline.
#[cfg(any(feature = "sched_edf", feature = "sched_llft", feature = "sched_gedf"))]
const fn system_relative_deadline(priority: u8) -> u64 {
    if cfg!(target_pointer_width = "32") {
        panic!("SYSTEM_SCHED (AWKERNEL_SYSTEM_SCHED) must be prioritized_fifo or prioritized_rr on 32-bit targets.");
    }

    const UNIT: u64 = 100_000;
    (HIGHEST_PRIORITY - priority + 1) as u64 * UNIT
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
///   - GEDF scheduler.
/// - The fourth highest priority.
///   - Prioritized FIFO scheduler.
/// - The fifth highest priority.
///   - Prioritized Round-Robin scheduler.
/// - The lowest priority.
///   - Panicked scheduler.
///
/// The disabled schedulers are left out, and the order of the others is kept.
static PRIORITY_LIST: &[SchedulerType] = &[
    #[cfg(feature = "sched_edf")]
    SchedulerType::EDF(0, CpuSet::empty()),
    #[cfg(feature = "sched_llft")]
    SchedulerType::LLFT(0, CpuSet::empty()),
    #[cfg(feature = "sched_gedf")]
    SchedulerType::GEDF(0),
    #[cfg(feature = "sched_prioritized_fifo")]
    SchedulerType::PrioritizedFIFO(0),
    #[cfg(feature = "sched_prioritized_rr")]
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
    /// `claim[cpu]` is the request of the highest priority among the
    /// preemption requests made on `cpu` and not handled yet.
    ///
    /// A woken task always goes to its run queue, and the preemption IPI
    /// only tells the CPU to examine the run queues again. The claim makes
    /// consecutive wakes choose different CPUs: a CPU counts as running a
    /// task of the claimed priority until it handles the request.
    ///
    /// A claim is cleared when the CPU chooses its task again with
    /// `GLOBAL_WAKE_GET_MUTEX` held, i.e. in `get_next_task()` and
    /// `get_next_task_if()`. A claim can be stale: another CPU may have
    /// taken the task that made it. The CPU then examines the whole run
    /// queues, so no task is missed.
    ///
    /// A claim remains while the CPU runs no task, until `get_next_task()`
    /// handles it before the CPU runs a task again. The CPU still counts as
    /// running a task of the claimed priority then, because it takes the
    /// claimant first. A task of a higher priority woken in the meantime
    /// therefore replaces the claim, and does not wait for the claimant.
    /// No claim is made on an idle CPU that holds none.
    claim: [Option<Claim>; NUM_MAX_CPU],
}

/// The key of an entry of the run queue of a clustered scheduler:
/// `(ordering_time, wake_time)` and the sequence number given by the queue.
pub(crate) type ClusteredKey = affinity_btree_queue::PriorityKey<(u64, u64)>;

/// A preemption request that a CPU has not handled yet.
struct Claim {
    /// The priority of the task for which the preemption was requested.
    priority: PriorityValue,

    /// The task that made the claim. `None` if the claim was made by the
    /// tick of the PrioritizedRR scheduler, which requests a preemption for
    /// the head of the run queues and not for a particular task.
    claimant: Option<Claimant>,
}

/// A task that made a claim.
///
/// A CPU holds one claim. When a task of a higher priority claims a CPU that
/// already holds the claim of another task, that task loses its claim. This
/// can leave it waiting although it preempts a task on another CPU: a
/// clustered task claims a CPU of its set even if a CPU outside the set runs
/// a task of a lower priority. A claimant that loses its claim therefore
/// requests a preemption again.
///
/// The tasks of a clustered scheduler have CPU affinity, so it also matters
/// which CPU takes which task. Suppose T1 (CPUs {1, 2}, the earlier
/// deadline) claims CPU 1 and T2 (CPU {2}) claims CPU 2. If CPU 2 took T1,
/// the head of the run queue for it, T2 would wait for T1 while CPU 1 keeps
/// running a task of a lower priority. A CPU therefore takes the clustered
/// task that claimed it, if that task is still in the run queue, before it
/// examines the head of the run queues.
///
/// The other schedulers have no affinity. Every CPU sees the same head of
/// their run queues, so a CPU takes the head and not the claimant.
struct Claimant {
    task: Arc<Task>,

    /// The key of `task` in the run queue if it is a clustered task. A task
    /// that is dequeued and woken again gets another key, so a stale
    /// claimant is not found in the queue.
    key: Option<ClusteredKey>,
}

/// For exclusion execution of `wake_task` and `get_next` across all schedulers.
/// In order to resolve priority inversion in multiple priority-based schedulers,
/// the decision to preempt, dequeuing, enqueuing, and updating of RUNNING must be executed exclusively.
static GLOBAL_WAKE_GET_MUTEX: Mutex<SchedState> = Mutex::new(SchedState {
    claim: [const { None }; NUM_MAX_CPU],
});

/// Request a preemption for `task`, which the caller has just pushed to its
/// run queue, if it must preempt a running task. `cpus` is the set of CPUs
/// `task` may run on, and `key` is the key of `task` in the run queue if it
/// is a clustered task.
///
/// The victim is the CPU among `cpus` whose task has the lowest priority,
/// where a CPU with a pending request counts as running a task of the
/// claimed priority (see [`SchedState`]). This holds even if the CPU runs no
/// task, because it takes the claimant first when it chooses its next task.
/// Idle CPUs without a request are skipped: an idle CPU takes the task from
/// the run queue by itself, and the request is sent anyway because a
/// sleeping CPU is woken only through the primary CPU. Whichever CPU is
/// first takes the task, and the other one finds nothing to do.
///
/// `task` stays in the run queue. The victim dequeues it, or the head of the
/// run queues, in `get_next_task_if()` if that task preempts its running
/// task at that time.
///
/// If the request replaces the claim of another task, a preemption is
/// requested again for that task (see [`Claimant`]).
fn request_preemption(
    state: &mut SchedState,
    task: &Arc<Task>,
    key: Option<ClusteredKey>,
    cpus: impl Iterator<Item = usize>,
) {
    if !PREEMPTION_ENABLED {
        return;
    }

    let mut displaced = claim_victim(state, task, key, cpus);

    // Each claimant has a lower priority than the task that displaced it,
    // and a CPU holds one claim, so this loop ends within the number of the
    // CPUs.
    while let Some(claimant) = displaced {
        displaced = claim_victim_of(state, claimant);
    }
}

/// Request a preemption again for `claimant`, which has lost its claim.
///
/// Returns the task whose claim was replaced.
fn claim_victim_of(state: &mut SchedState, claimant: Claimant) -> Option<Claimant> {
    let Claimant { task, key } = claimant;

    match task.cpu_set {
        Some(cpu_set) => claim_victim(state, &task, key, cpu_set.iter()),
        None => claim_victim(state, &task, key, 0..num_cpu()),
    }
}

/// Choose the victim of `task` among `cpus`, and if `task` preempts it,
/// record the claim and send the request.
///
/// Returns the task whose claim was replaced.
fn claim_victim(
    state: &mut SchedState,
    task: &Arc<Task>,
    key: Option<ClusteredKey>,
    cpus: impl Iterator<Item = usize>,
) -> Option<Claimant> {
    let priority = task.priority.value();

    // (CPU ID, effective priority)
    let mut victim: Option<(usize, PriorityValue)> = None;

    for cpu_id in cpus {
        let running_id = get_task_running(cpu_id).task_id;

        // If the task has already been running, preempt is not required.
        if running_id == task.id {
            return None;
        }

        // A running task that is missing from the task table finished after
        // the read above, so this CPU counts as idle too.
        let running = if running_id == 0 {
            None
        } else {
            get_task(running_id)
        };

        let effective = match (running, &state.claim[cpu_id]) {
            (Some(running), Some(claim)) => running.priority.value().max(claim.priority),
            (Some(running), None) => running.priority.value(),

            // The CPU has finished its task and has not chosen the next one
            // yet. It counts as running a task of the claimed priority,
            // because `get_next_task()` takes a clustered claimant first,
            // and otherwise the head of the run queues, which is not lower
            // than a claimant still in the queue. If this CPU were skipped,
            // a task woken now would not claim it, and could wait for the
            // claimant of a lower priority.
            (None, Some(claim)) => claim.priority,

            // An idle CPU without a claim takes the task from the run queue
            // by itself.
            (None, None) => continue,
        };

        match victim {
            Some((_, lowest)) if effective >= lowest => (),
            _ => victim = Some((cpu_id, effective)),
        }
    }

    let (victim_cpu, effective) = victim?;

    // Only a strictly higher priority (scheduler priority, then task
    // priority; see `PriorityInfo`) preempts. Within a priority level the
    // schedulers are FIFO (PrioritizedFIFO, EDF/GEDF on equal deadlines) or
    // rotate by their own time quantum (PrioritizedRR), so a task woken
    // while an equal-priority task is running waits in the run queue
    // instead of displacing it. The quantum rotation is requested by
    // `PrioritizedRRScheduler::invoke_preemption_tick`.
    if priority <= effective {
        return None;
    }

    let claimant = Some(Claimant {
        task: task.clone(),
        key,
    });

    let replaced = state.claim[victim_cpu].replace(Claim { priority, claimant });
    send_preemption_request(victim_cpu);

    replaced.and_then(|claim| claim.claimant)
}

/// Tell `cpu_id` to examine the run queues again.
///
/// `GLOBAL_WAKE_GET_MUTEX` must be held by the caller (see
/// `set_need_preemption`).
fn send_preemption_request(cpu_id: usize) {
    let preempt_irq = awkernel_lib::interrupt::get_preempt_irq();
    set_need_preemption(cpu_id);

    // The error is not logged, because the logger can be the caller. A missing
    // interrupt controller is reported by `interrupt::sanity_check()`.
    let _ = awkernel_lib::interrupt::send_ipi(preempt_irq, cpu_id as u32);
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
    ///
    /// Only the preemption, the tick of the PrioritizedRR scheduler, and
    /// `get_next()` of the GEDF scheduler use this.
    #[cfg_attr(
        all(
            feature = "no_preempt",
            not(any(feature = "sched_gedf", feature = "sched_prioritized_rr"))
        ),
        allow(dead_code)
    )]
    fn get_next_if(&self, pred: &dyn Fn(PriorityValue) -> bool) -> ConditionalNext;

    /// Dequeue the entry `key` of the run queue, which made a claim on the
    /// calling CPU (see [`Claimant`]), but only if `pred` accepts its
    /// priority. As `get_next()` does, the dequeued task is marked as
    /// running on the calling CPU.
    ///
    /// Returns [`ConditionalNext::Empty`] if the entry is no longer in the
    /// run queue, or if its task has finished. `pred` can be called for an
    /// entry that is no longer in the run queue.
    ///
    /// Only clustered schedulers make such a claim, and they must override
    /// this.
    fn get_claimed_if(
        &self,
        _key: &ClusteredKey,
        _pred: &dyn Fn(PriorityValue) -> bool,
    ) -> ConditionalNext {
        ConditionalNext::Empty
    }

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

    // This CPU chooses its task now, so a preemption requested on it has
    // nothing left to do. The task that claimed this CPU is taken first
    // (see `Claimant`).
    let claim = withdraw_preemption_request(&mut state, awkernel_lib::cpu::cpu_id());

    if let Some(Claimant {
        task,
        key: Some(key),
    }) = claim.and_then(|claim| claim.claimant)
    {
        let scheduler = get_scheduler(&task.scheduler_name());
        if let ConditionalNext::Taken(task) = scheduler.get_claimed_if(&key, &|_| true) {
            return Some(task);
        }
    }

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
pub(crate) enum ConditionalNext {
    /// The run queue has no executable task.
    Empty,

    /// The head of the run queue was rejected and is left in the queue.
    #[cfg_attr(feature = "no_preempt", allow(dead_code))]
    Rejected,

    /// The head of the run queue was accepted and dequeued.
    Taken(Arc<Task>),
}

/// Withdraw the preemption request on `cpu_id`, which chooses its task
/// again with `GLOBAL_WAKE_GET_MUTEX` held. Returns the claim on `cpu_id`.
fn withdraw_preemption_request(state: &mut SchedState, cpu_id: usize) -> Option<Claim> {
    clear_preemption_request(cpu_id);
    state.claim[cpu_id].take()
}

/// Dequeue the next executable task for the calling CPU only if `pred`
/// accepts its priority. This handles a preemption request on the calling
/// CPU, and the request is withdrawn.
///
/// The task that claimed the calling CPU is examined first if it is a
/// clustered task (see [`Claimant`]). If it is no longer in the run queue,
/// or `pred` rejects it, the head of the run queues is examined in the order
/// of the priorities of the schedulers, except that panicked tasks are never
/// taken. If `pred` rejects the head too, the run queues are left untouched,
/// so the task keeps its position in the queue, and `None` is returned.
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

    let claim = withdraw_preemption_request(&mut state, awkernel_lib::cpu::cpu_id());

    let mut rejected = None;

    if let Some(Claimant {
        task,
        key: Some(key),
    }) = claim.and_then(|claim| claim.claimant)
    {
        let scheduler = get_scheduler(&task.scheduler_name());
        match scheduler.get_claimed_if(&key, &pred) {
            ConditionalNext::Empty => (),
            ConditionalNext::Rejected => {
                rejected = Some(Claimant {
                    task,
                    key: Some(key),
                })
            }
            ConditionalNext::Taken(task) => return Some(task),
        }
    }

    // As in `get_next_task()`, the run queues of the clustered schedulers
    // are examined only if a clustered task is queued.
    let first = if crate::task::NUM_CLUSTERED_TASKS_IN_QUEUE.load(Ordering::Relaxed) > 0 {
        0
    } else {
        get_num_clustered_schedulers()
    };

    let mut next = None;

    for scheduler_type in &PRIORITY_LIST[first..] {
        match get_scheduler(scheduler_type).get_next_if(&pred) {
            ConditionalNext::Empty => (),
            ConditionalNext::Rejected => break,
            ConditionalNext::Taken(task) => {
                next = Some(task);
                break;
            }
        }
    }

    // The claimant does not preempt the task that this CPU runs now, and it
    // has lost its claim. Another CPU of its set may run a task of a lower
    // priority, so request a preemption for it again. This is done after
    // `next` is stored as the running task of this CPU.
    let mut displaced = rejected;
    while let Some(claimant) = displaced {
        displaced = claim_victim_of(&mut state, claimant);
    }

    next
}

/// True if `task` is a PrioritizedRR task that has used up its time quantum.
#[cfg(all(not(feature = "no_preempt"), feature = "sched_prioritized_rr"))]
pub(crate) fn rr_quantum_expired(task: &Task) -> bool {
    matches!(task.scheduler_name(), SchedulerType::PrioritizedRR(_))
        && prioritized_rr::SCHEDULER.quantum_expired(task)
}

/// No task has a time quantum without the PrioritizedRR scheduler.
#[cfg(all(not(feature = "no_preempt"), not(feature = "sched_prioritized_rr")))]
pub(crate) fn rr_quantum_expired(_task: &Task) -> bool {
    false
}

/// Return the priority of the task that `get_next_task()` would return on
/// the primary CPU, without dequeuing it. Panicked tasks are ignored.
///
/// The run queues of the clustered schedulers are not examined: the primary
/// CPU is in the CPU set of no clustered task, so it finds no task there.
///
/// `GLOBAL_WAKE_GET_MUTEX` must be held by the caller, which `_state`
/// witnesses.
#[cfg(feature = "sched_prioritized_rr")]
fn peek_next_task_priority(_state: &SchedState) -> Option<PriorityValue> {
    let head = core::cell::Cell::new(None);

    // A predicate that rejects everything leaves the run queues untouched
    // and reports the priority of the first head it is asked about.
    let record = |priority| {
        head.set(Some(priority));
        false
    };

    for scheduler_type in &PRIORITY_LIST[get_num_clustered_schedulers()..] {
        match get_scheduler(scheduler_type).get_next_if(&record) {
            ConditionalNext::Empty => (),
            ConditionalNext::Rejected => break,
            ConditionalNext::Taken(_) => {
                unreachable!("a predicate that rejects every priority dequeued a task")
            }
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
    task_info.state = State::Running;
    task_info.update_last_executed();
    set_current_task(awkernel_lib::cpu::cpu_id(), task.id);
}

/// A run queue without CPU affinity, as [`take_head_if`] uses it.
#[cfg(any(
    feature = "sched_gedf",
    feature = "sched_prioritized_fifo",
    feature = "sched_prioritized_rr"
))]
trait HeadQueue {
    /// Return the task at the head of the queue without removing it.
    fn head(&self) -> Option<&Arc<Task>>;

    /// Remove the task that `head` returns.
    fn remove_head(&mut self);
}

/// The body of [`Scheduler::get_next_if`] for the schedulers whose run queue
/// has no CPU affinity.
///
/// Finished tasks at the head of the queue are discarded as `get_next()`
/// does. The lock of the run queue must be held by the caller.
#[cfg(any(
    feature = "sched_gedf",
    feature = "sched_prioritized_fifo",
    feature = "sched_prioritized_rr"
))]
fn take_head_if(
    queue: &mut impl HeadQueue,
    pred: &dyn Fn(PriorityValue) -> bool,
) -> ConditionalNext {
    loop {
        let Some(task) = queue.head().cloned() else {
            return ConditionalNext::Empty;
        };

        let mut node = MCSNode::new();
        let mut task_info = task.info.lock(&mut node);

        if matches!(task_info.state, State::Terminated | State::Panicked) {
            drop(task_info);
            queue.remove_head();
            NUM_TASK_IN_QUEUE.fetch_sub(1, Ordering::Relaxed);
            continue;
        }

        if !pred(task.priority.value()) {
            return ConditionalNext::Rejected;
        }

        queue.remove_head();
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
        #[cfg(feature = "sched_prioritized_fifo")]
        SchedulerType::PrioritizedFIFO(_) => &prioritized_fifo::SCHEDULER,
        #[cfg(feature = "sched_prioritized_rr")]
        SchedulerType::PrioritizedRR(_) => &prioritized_rr::SCHEDULER,
        #[cfg(feature = "sched_edf")]
        SchedulerType::EDF(_, _) => &edf::SCHEDULER,
        #[cfg(feature = "sched_llft")]
        SchedulerType::LLFT(_, _) => &llft::SCHEDULER,
        #[cfg(feature = "sched_gedf")]
        SchedulerType::GEDF(_) => &gedf::SCHEDULER,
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
#[cfg(any(feature = "sched_edf", feature = "sched_llft"))]
pub(crate) struct ClusteredTask<T> {
    inner: Option<T>,
}

#[cfg(any(feature = "sched_edf", feature = "sched_llft"))]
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

#[cfg(any(feature = "sched_edf", feature = "sched_llft"))]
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

/// Request the rotation of each running PrioritizedRR task that has used up
/// its time quantum. Returns the time after which this function must be
/// called again, or `None` if no PrioritizedRR task is running.
#[cfg(feature = "sched_prioritized_rr")]
fn rotate_expired_tasks() -> Option<Duration> {
    use crate::task::{get_current_task, get_scheduler_type_by_task_id};

    if !PREEMPTION_ENABLED {
        return None;
    }

    (1..num_cpu())
        .filter_map(|cpu_id| {
            let task_id = get_current_task(cpu_id)?;
            match get_scheduler_type_by_task_id(task_id)? {
                SchedulerType::PrioritizedRR(_) => {
                    prioritized_rr::SCHEDULER.invoke_preemption_tick(cpu_id, task_id)
                }
                _ => None,
            }
        })
        .min()
}

/// No task has a time quantum without the PrioritizedRR scheduler.
#[cfg(not(feature = "sched_prioritized_rr"))]
fn rotate_expired_tasks() -> Option<Duration> {
    None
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
    let mut quantum_wait = rotate_expired_tasks();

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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn priorities_follow_the_list() {
        for pair in PRIORITY_LIST.windows(2) {
            assert!(get_priority(&pair[0]) > get_priority(&pair[1]));
        }
        assert_eq!(get_priority(&SchedulerType::Panicked), 0);
    }

    #[cfg(all(
        feature = "sched_llft",
        feature = "sched_gedf",
        feature = "sched_prioritized_fifo"
    ))]
    #[test]
    fn gedf_is_between_llft_and_prioritized_fifo() {
        let gedf = SchedulerType::GEDF(10);
        assert!(gedf.equals(&SchedulerType::GEDF(20)));
        assert!(!gedf.is_clustered());
        assert!(get_priority(&SchedulerType::LLFT(0, CpuSet::empty())) > get_priority(&gedf));
        assert!(get_priority(&gedf) > get_priority(&SchedulerType::PrioritizedFIFO(0)));
    }

    #[cfg(feature = "sched_prioritized_fifo")]
    #[test]
    fn system_scheduler_is_prioritized_fifo_by_default() {
        let default = SchedulerType::PrioritizedFIFO(16);
        assert_eq!(system_scheduler(None, None, 16), default);
        assert_eq!(system_scheduler(Some(""), Some(""), 16), default);
        assert_eq!(
            system_scheduler(None, Some("31"), 16),
            SchedulerType::PrioritizedFIFO(31)
        );
    }

    #[test]
    fn main_task_has_the_highest_priority_by_default() {
        assert_eq!(DEFAULT_MAIN_PRIORITY, 31);
        assert_eq!(DEFAULT_SERVICE_PRIORITY, 16);
    }

    #[cfg(not(feature = "sched_prioritized_fifo"))]
    #[test]
    #[should_panic(expected = "is not enabled")]
    fn system_scheduler_must_be_set_without_prioritized_fifo() {
        system_scheduler(None, None, 16);
    }

    #[test]
    fn system_scheduler_is_selected_by_name() {
        #[cfg(feature = "sched_prioritized_rr")]
        assert_eq!(
            system_scheduler(Some("prioritized_rr"), Some("0"), 16),
            SchedulerType::PrioritizedRR(0)
        );
        #[cfg(feature = "sched_gedf")]
        assert_eq!(
            system_scheduler(Some("gedf"), None, 16),
            SchedulerType::GEDF(1_600_000)
        );
        #[cfg(feature = "sched_edf")]
        assert_eq!(
            system_scheduler(Some("edf"), Some("31"), 16),
            SchedulerType::EDF(100_000, CpuSet::all())
        );
        #[cfg(feature = "sched_llft")]
        assert_eq!(
            system_scheduler(Some("llft"), Some("0"), 16),
            SchedulerType::LLFT(3_200_000, CpuSet::all())
        );
    }

    #[test]
    #[should_panic(expected = "must be an enabled scheduler")]
    fn unknown_system_scheduler_is_rejected() {
        system_scheduler(Some("fifo"), None, 16);
    }

    #[test]
    #[should_panic(expected = "between 0 and 31")]
    fn system_priority_out_of_range_is_rejected() {
        system_scheduler(None, Some("32"), 16);
    }
}
