use crate::{
    scheduler::{get_next_task_if, rr_quantum_expired, Scheduler},
    task::{get_current_task, get_task, set_current_task, Task},
};
use alloc::{collections::VecDeque, sync::Arc};
use array_macro::array;
use awkernel_lib::{
    context::context_switch,
    cpu::NUM_MAX_CPU,
    interrupt::{self, InterruptGuard},
    sync::mutex::{MCSNode, Mutex},
    unwind::catch_unwind,
};
use core::sync::atomic::{AtomicUsize, Ordering};
use thread::PtrWorkerThreadContext;

pub mod thread;

/// Threads to be moved to THREADS::pooled.
static THREAD_POOL: [Mutex<VecDeque<PtrWorkerThreadContext>>; NUM_MAX_CPU] =
    array![_ => Mutex::new(VecDeque::new()); NUM_MAX_CPU];

/// Tasks to be rescheduled.
static PREEMPTED_TASKS: [Mutex<VecDeque<Arc<Task>>>; NUM_MAX_CPU] =
    array![_ => Mutex::new(VecDeque::new()); NUM_MAX_CPU];

/// Tasks to be executed next.
static NEXT_TASK: [Mutex<VecDeque<Arc<Task>>>; NUM_MAX_CPU] =
    array![_ => Mutex::new(VecDeque::new()); NUM_MAX_CPU];

static NUM_PREEMPTION: AtomicUsize = AtomicUsize::new(0);

/// The current thread yields to `next_ctx`, and the current thread will be pooled.
pub unsafe fn yield_and_pool(next_ctx: PtrWorkerThreadContext) {
    let mut current_ctx = thread::take_current_context();

    push_to_thread_pool(current_ctx.clone());

    let current_cpu_ctx = current_ctx.get_cpu_context_mut();
    let next_cpu_ctx = next_ctx.get_cpu_context();

    unsafe { context_switch(current_cpu_ctx, next_cpu_ctx) };

    // [resume] This (previously pooled) worker thread was switched to. Close
    // the exchange sample here; set_current_context() and re_schedule() below
    // are accounted to Kernel.
    #[cfg(feature = "perf")]
    super::perf::start_kernel();

    thread::set_current_context(current_ctx);

    re_schedule();
}

/// The thread of `current_task` yields to `next_thread`.
/// The current thread will be preempted, and waked soon.
fn yield_preempted_and_wake_task(current_task: Arc<Task>, next_thread: PtrWorkerThreadContext) {
    let cpu_id = awkernel_lib::cpu::cpu_id();

    let mut current_ctx = thread::take_current_context();

    {
        let mut node = MCSNode::new();
        let mut info = current_task.info.lock(&mut node);
        info.set_preempt_context(current_ctx.clone());
        info.state = super::State::Preempted;
        info.num_preempt += 1;
    }

    {
        let mut node = MCSNode::new();
        let mut tasks = PREEMPTED_TASKS[cpu_id].lock(&mut node);
        tasks.push_front(current_task);
    }

    NUM_PREEMPTION.fetch_add(1, Ordering::Relaxed);

    let current_cpu_ctx = current_ctx.get_cpu_context_mut();
    let next_cpu_ctx = next_thread.get_cpu_context();

    unsafe {
        // Save the current context.
        context_switch(current_cpu_ctx, next_cpu_ctx);

        // [resume] This task was switched to (possibly on a different CPU).
        // Close the exchange sample (ContextSwitch or ContextSwitchMain) here;
        // set_current_context() and re_schedule() below are switch aftermath,
        // accounted to Kernel, not to this task.
        #[cfg(feature = "perf")]
        super::perf::start_kernel();

        thread::set_current_context(current_ctx);
    }

    re_schedule();

    // The switch aftermath is done; from here on this task runs its own code.
    #[cfg(feature = "perf")]
    super::perf::start_task();
}

fn re_schedule() {
    let cpu_id = awkernel_lib::cpu::cpu_id();

    {
        let mut node = MCSNode::new();
        let mut tasks = PREEMPTED_TASKS[cpu_id].lock(&mut node);

        while let Some(task) = tasks.pop_front() {
            let panicked = {
                let mut node = MCSNode::new();
                let info = task.info.lock(&mut node);
                info.panicked
            };

            // As `Task::wake()` does, a panicked task goes to the scheduler
            // of panicked tasks. The scheduler it was spawned with does not
            // accept it anymore.
            if panicked {
                crate::scheduler::panicked::SCHEDULER.wake_task(task);
            } else {
                task.scheduler.wake_task(task);
            }
        }
    }

    {
        let mut node = MCSNode::new();
        let mut pool = THREAD_POOL[cpu_id].lock(&mut node);

        while let Some(thread) = pool.pop_front() {
            thread::make_thread_pooled(thread);
        }
    }
}

/// Initialization for worker threads executed first.
pub fn init() {
    let ctx = PtrWorkerThreadContext::new();
    thread::set_current_context(ctx);
}

fn push_to_thread_pool(ctx: PtrWorkerThreadContext) {
    let cpu_id = awkernel_lib::cpu::cpu_id();

    let mut node = MCSNode::new();
    let mut pool = THREAD_POOL[cpu_id].lock(&mut node);

    pool.push_back(ctx);
}

/// Handle a preemption request on this CPU.
///
/// A request only tells this CPU to examine the run queues again: the task
/// that caused it is in its run queue, and another CPU may have taken it
/// already. The head of the run queues is dequeued only if it preempts the
/// running task now, so a task that does not run here keeps its position in
/// the queue.
unsafe fn do_preemption() {
    let cpu_id = awkernel_lib::cpu::cpu_id();

    // If there is a running task on this CPU core, preemption will be performed.
    // Otherwise, `run_main` takes the next task from the run queues by itself.
    // The request is left as it is: `scheduler::get_next_task()` withdraws it
    // and takes the task that made it.
    let Some(current_task) = get_current_task(cpu_id).and_then(get_task) else {
        return;
    };

    let current_task_id = current_task.id;
    let current_priority = current_task.priority.value();

    // Only a strictly higher-priority task preempts the running task; on
    // equal priority the queued task waits (FIFO within a priority level).
    //
    // The one exception is the PrioritizedRR time quantum. When the quantum
    // of the running task has expired, a task of equal priority takes over
    // so that the quantum rotates equal-priority tasks. `PriorityInfo`
    // includes the scheduler priority, and a panicked task is never taken,
    // so equal priority implies that the queued task is a PrioritizedRR
    // task too.
    //
    // The expiry is judged here and not by the sender of the request, so a
    // request sent by a wake path rotates the tasks too if the quantum has
    // expired by now.
    let quantum_expired = rr_quantum_expired(&current_task);

    // `next` is marked as running, its time quantum is started, and it is
    // stored as the running task of this CPU before the mutex of the
    // schedulers is released, as `Scheduler::get_next()` does. `next`
    // resumes either on its own thread or on a new thread via `NEXT_TASK`.
    let Some(next) = get_next_task_if(|head| {
        head > current_priority || (quantum_expired && head == current_priority)
    }) else {
        return;
    };

    #[cfg(feature = "dvfs")]
    let freq;

    if let Some(next_thread) = {
        let mut node = MCSNode::new();
        let mut task_info = next.info.lock(&mut node);

        #[cfg(feature = "dvfs")]
        {
            freq = task_info.get_freq();
        }

        task_info.take_preempt_context()
    } {
        #[cfg(feature = "dvfs")]
        super::apply_task_freq(cpu_id, freq);

        // If the next task is a preempted task, yield to it.
        yield_preempted_and_wake_task(current_task, next_thread);
    } else {
        // Otherwise, get a thread from the thread pool or create a new thread.

        let next_thread = if let Some(t) = thread::take_pooled_thread() {
            // If there is a thread in the thread pool, use it,
            t
        } else if let Ok(mut t) = thread::create_thread(thread_entry, 0) {
            // or create a new thread.

            // Set an argument.
            unsafe { t.set_argument(t.get_cpu_context() as *const _ as usize) };

            t
        } else {
            // failed to create thread.
            log::warn!("failed to create a worker thread.");

            // `next` does not run. `current_task` keeps running on this CPU,
            // so revert the running task ID.
            //
            // The state of `next` becomes `Preempted` and not `Runnable`, as
            // if it had been preempted before its first instruction: this wake
            // resumes its job and releases no new one, so the scheduler must
            // not postpone its deadline. `next` has no preemption context, so
            // `run_main` polls it as it does a `Runnable` task.
            //
            // `next` has left the run queue, so it goes back to the tail of
            // its priority level. This happens only on this failure.
            {
                let mut node = MCSNode::new();
                let mut task_info = next.info.lock(&mut node);
                if task_info.state == super::State::Running {
                    task_info.state = super::State::Preempted;
                }
            }

            set_current_task(cpu_id, current_task_id);

            next.scheduler.wake_task(next);
            return;
        };

        {
            let cpu_id = awkernel_lib::cpu::cpu_id();

            // Insert the next task to the queue.
            let mut node = MCSNode::new();
            let mut next_task = NEXT_TASK[cpu_id].lock(&mut node);

            next_task.push_back(next);
        }

        yield_preempted_and_wake_task(current_task, next_thread);
    }
}

extern "C" fn thread_entry(arg: usize) -> ! {
    // Use only the primary heap memory region.

    #[cfg(feature = "perf")]
    super::perf::start_kernel();

    #[cfg(not(feature = "std"))]
    unsafe {
        awkernel_lib::heap::TALLOC.use_primary()
    };

    let ctx = unsafe { PtrWorkerThreadContext::with_context(arg) };
    thread::set_current_context(ctx);

    // Disable interrupt.
    interrupt::disable();

    // Re-schedule the preempted task.
    re_schedule();

    // Run the main function.
    super::run_main();

    awkernel_lib::delay::wait_forever();
}

/// Preempt to the next executable task.
///
/// # Safety
///
/// Do not call this function during mutex locking.
pub unsafe fn preemption() {
    // [start] context_switch
    // NOTE(nokosaaan): Placed here rather than at the call site: calling into
    // the perf module from there would create a circular dependency between
    // crates. Placing it in architecture-specific interrupt-handling code was
    // also considered, but that would skip this accounting on architectures
    // other than the one handled there. This location runs for every
    // architecture and is reached immediately after the call site, so it is
    // judged appropriate for now; this may need to change if the surrounding
    // structure changes in the future.
    #[cfg(feature = "perf")]
    super::perf::start_context_switch();

    let _int_guard = InterruptGuard::new();

    let _heap_guard = {
        let heap_guard = awkernel_lib::heap::TALLOC.save();
        awkernel_lib::heap::TALLOC.use_primary();
        heap_guard
    };

    // `do_preemption` withdraws the preemption request with the mutex of the
    // schedulers held, so that a request made after it has chosen the task
    // to run is not lost.
    if let Err(e) = catch_unwind(|| do_preemption()) {
        awkernel_lib::heap::TALLOC.use_primary_then_backup();
        log::error!("caught panic!: {e:?}");
    }
}

/// Voluntary preempt to the next executable task.
///
/// # Safety
///
/// Do not call this function during mutex locking.
pub unsafe fn voluntary_preemption() {
    let cpu_id = awkernel_lib::cpu::cpu_id();

    // If there is no task running on this CPU core, just return.
    if super::RUNNING[cpu_id].load(Ordering::Relaxed) == 0 {
        return;
    }

    // If preemption is not requested, just return.
    if !super::PREEMPTION_REQUEST[cpu_id].load(Ordering::Acquire) {
        return;
    }

    preemption();
}

pub fn get_next_task() -> Option<Arc<Task>> {
    let mut node = MCSNode::new();
    let mut next_task = NEXT_TASK[awkernel_lib::cpu::cpu_id()].lock(&mut node);
    next_task.pop_front()
}

pub fn get_num_preemption() -> usize {
    NUM_PREEMPTION.load(Ordering::Relaxed)
}
