# Scheduler

`Scheduler` is a trait for the scheduler and defined in [awkernel_async_lib/src/scheduler.rs](https://github.com/tier4/awkernel/blob/main/awkernel_async_lib/src/scheduler.rs) as follows.

```rust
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
```

There are several functions regarding the scheduler in [awkernel_async_lib/src/scheduler.rs](https://github.com/tier4/awkernel/blob/main/awkernel_async_lib/src/scheduler.rs).

| function                                      | description                   |
| --------------------------------------------- | ----------------------------- |
| `fn get_next_task()`                          | Get the next executable task. |
| `fn get_scheduler(sched_type: &SchedulerType)` | Get a scheduler.              |

`SchedulerType` is an enum for the scheduler type and defined in [awkernel_async_lib/src/scheduler.rs](https://github.com/tier4/awkernel/blob/main/awkernel_async_lib/src/scheduler.rs) as follows.

```rust
pub enum SchedulerType {
    EDF(u64, CpuSet), // relative deadline and CPU affinity set
    LLFT(u64, CpuSet), // relative deadline and CPU affinity set
    GEDF(u64), // relative deadline
    PrioritizedFIFO(u8),
    PrioritizedRR(u8),
    Panicked,
}
```

Each variant except `Panicked` exists only if the scheduler is enabled (see [Selecting Schedulers](#selecting-schedulers)).

## SleepingTasks

`SleepingTasks` is a struct for managing sleeping tasks and defined in [awkernel_async_lib/src/scheduler.rs](https://github.com/tier4/awkernel/blob/main/awkernel_async_lib/src/scheduler.rs) as follows.

```rust
struct SleepingTasks {
    delta_list: DeltaList<Box<dyn FnOnce() + Send>>,
    base_time: u64,
}
```

`SleepingTasks` struct has the following functions.

| function                                                                    | description                            |
| --------------------------------------------------------------------------- | -------------------------------------- |
| `fn new()`                                                                  | Create a new `SleepingTasks` instance. |
| `fn sleep_task(&mut self, handler: Box<dyn FnOnce() + Send>, mut dur: u64)` | Sleep a task for a certain duration.   |
| `fn wake_task(&mut self)`                                                   | Wake up tasks after sleep.             |

## Scheduler Implementation

Some schedulers are implemented under the folder [awkernel_async_lib/src/scheduler](https://github.com/tier4/awkernel/tree/main/awkernel_async_lib/src/scheduler).

```shell
$ ls awkernel_async_lib/src/scheduler
> clustered.rs  edf.rs  gedf.rs  llft.rs  panicked.rs  prioritized_fifo.rs  prioritized_rr.rs
```

A scheduler can be implemented by implementing `Scheduler` Trait.
Each scheduler must be registered in the following three locations.
`fn get_next_task()`, `fn get_scheduler(sched_type: &SchedulerType)` and `pub enum SchedulerType`.

The schedulers are ordered by `PRIORITY_LIST`. A task of a scheduler with a higher priority always precedes and preempts a task of a scheduler with a lower priority. From the highest, the order is EDF, LLFT, GEDF, PrioritizedFIFO, PrioritizedRR, and Panicked.

### Selecting Schedulers

Each scheduler is compiled only if its cargo feature of `awkernel_async_lib` is enabled. The Panicked scheduler is always compiled.

| feature                  | scheduler       |
| ------------------------ | --------------- |
| `sched_edf`              | EDF             |
| `sched_llft`             | LLFT            |
| `sched_gedf`             | GEDF            |
| `sched_prioritized_fifo` | PrioritizedFIFO |
| `sched_prioritized_rr`   | PrioritizedRR   |
| `sched_all` (default)    | all of them     |

All schedulers are enabled by default. To select some of them, set `SCHED` to their names without the prefix `sched_`.

```shell
$ make x86_64 RELEASE=1 SCHED="gedf prioritized_fifo"
```

With cargo, disable the default features of `awkernel_userland` and enable the features of the same names, for example `cargo check_x86 --no-default-features --features sched_gedf,sched_prioritized_fifo`.

- At least one scheduler must be enabled; otherwise, the build fails.
- A disabled scheduler has no variant in `SchedulerType`, so using it is a compile error. A crate that uses a scheduler must therefore enable its feature in its own `Cargo.toml`. Because cargo unifies features, enabling an application also enables the schedulers it uses, even if `SCHED` does not name them.
### Scheduler of the Main Task and the Services

The main task, which runs the userland, uses `SchedulerType::system_main()`, and the services, including the shell, use `SchedulerType::system_service()`. Both are PrioritizedFIFO by default. The priority of the main task is 31, the highest, because it only starts the applications and then finishes. The priority of the services is 16. The following variables change them at build time.

| make variable      | environment variable        | value                                                                      | default            |
| ------------------ | --------------------------- | -------------------------------------------------------------------------- | ------------------ |
| `SYSTEM_SCHED`     | `AWKERNEL_SYSTEM_SCHED`     | `edf`, `llft`, `gedf`, `prioritized_fifo`, or `prioritized_rr`             | `prioritized_fifo` |
| `MAIN_PRIORITY`    | `AWKERNEL_MAIN_PRIORITY`    | Priority of the main task, from 0 (lowest) to 31 (highest)                 | 31                 |
| `SERVICE_PRIORITY` | `AWKERNEL_SERVICE_PRIORITY` | Priority of the services and the shell, from 0 (lowest) to 31 (highest)    | 16                 |

```shell
$ make x86_64 RELEASE=1 SCHED="gedf prioritized_rr" SYSTEM_SCHED=gedf SERVICE_PRIORITY=0
```

- With the default `SYSTEM_SCHED`, a PrioritizedFIFO task of an application precedes the services if its priority is 17 or higher, and it waits for them if its priority is 15 or lower. A service yields while it has work to do, but a task of a lower priority does not run on that core until the work is done.
- EDF, LLFT, and GEDF have no fixed priority, so they get a relative deadline of `(32 - priority) * 100` ms.
- The priorities are compared only within the same scheduler. Between schedulers, the order described in [Scheduler Implementation](#scheduler-implementation) decides.
  - If `SYSTEM_SCHED` is `edf`, `llft`, or `gedf`, the main task and the services precede every PrioritizedFIFO and PrioritizedRR task, even `PrioritizedFIFO(31)`. `SERVICE_PRIORITY` cannot put the services below them. Among the tasks of the same scheduler, the deadline decides, so a job of an application with an earlier deadline precedes the main task even if `MAIN_PRIORITY` is 31.
  - If `SYSTEM_SCHED` is `prioritized_rr`, every PrioritizedFIFO task, even `PrioritizedFIFO(0)`, precedes the main task and the services, whatever `MAIN_PRIORITY` and `SERVICE_PRIORITY` are.
- `make` also enables the scheduler that `SYSTEM_SCHED` names. With cargo, enable its feature as well.
- The build of `awkernel_async_lib` fails if a value is invalid or the scheduler is not enabled. In particular, `SYSTEM_SCHED` is required if PrioritizedFIFO is disabled.
- EDF, LLFT, and GEDF do not work on 32-bit targets, because `PriorityInfo` has only 24 bits for the priority of a task there. `SYSTEM_SCHED` must be `prioritized_fifo` or `prioritized_rr`.

### EDF Scheduler

The Earliest Deadline First (EDF) scheduler is implemented in [edf.rs](https://github.com/tier4/awkernel/blob/main/awkernel_async_lib/src/scheduler/edf.rs). This scheduler restricts each task to a set of CPU cores (a cluster), specified as a `CpuSet` bitmask. A one-bit `CpuSet` pins a task to a single core (partitioned EDF), and `CpuSet::all()` lets it run on every worker core (global EDF).

The scheduler holds a single affinity-aware priority queue, [`AffinityBTreeQueue`](https://crates.io/crates/affinity_btree_queue), backed by an augmented B-tree. Each entry carries `(priority, affinity, task)`, where the priority is the pair `(absolute_deadline, wake_time)`; smaller values dequeue first, so tasks are ordered by earliest deadline with wake time as a tie-breaker. Every B-tree node stores the OR of the affinities in its subtree, which lets `pop_for_cpu(cpu)` find the earliest-deadline task runnable on `cpu` in logarithmic time while skipping subtrees with no eligible entry.

EDF defines its ordering in `edf.rs` and uses the affinity queue and preemption implementation in `clustered.rs`. `SchedulerType::EDF(relative_deadline, cpu_set)` uses `uptime + relative_deadline` for standalone tasks and delegates DAG tasks to `calculate_and_update_dag_deadline()`.

The scheduler uses that same deadline for the queue key and for `PriorityInfo`, which becomes `MAX_TASK_PRIORITY - absolute_deadline`, so an earlier deadline gives a higher priority. A deadline later than `MAX_TASK_PRIORITY` is clamped to it, as is the ordering key of LLFT. The scheduler always pushes a woken task into the queue with its `cpu_set` as the affinity mask, so every core of the set can take it. `request_preemption()` then handles preemption. If the task is already running, the scheduler does not preempt. Otherwise, the scheduler chooses the core running the lowest-priority task among the busy cores of the set, where a core with a preemption request that it has not handled yet counts as running a task of the requested priority. A core that has finished its task and holds such a request counts as busy too: it takes the requested task first when it chooses its next task, so a task of a higher priority woken in the meantime replaces the request instead of waiting for the requested task. If the new task has a higher priority than that, the scheduler records the request for the core and sends an IPI to it. The IPI only tells the core to examine the run queues again: its handler dequeues the task that made the request, or the task at the head of the queue for that core if the former has left the queue, if that task has a higher priority than the running task at that time, and otherwise leaves the queue untouched. Against another EDF task, a higher priority means an earlier deadline. An EDF task preempts a task of a lower-priority scheduler whatever its deadline.

An idle core in the set does not stop the preemption request. A sleeping core runs a queued task only after the primary CPU wakes it, so the request is sent anyway. Whichever core is first takes the task: if the idle core takes it, the handler on the other core finds nothing to do, and no task is preempted. Otherwise the preemption can be unneeded, and the preempted task waits for the primary CPU to wake a sleeping core. If the set of the preempted task holds no idle core, the preempted task waits for its own core while the idle core stays idle.

The request records the task that made it together with its key in the queue, and the core takes that task before the head of the queue. This matters because of the affinity. Suppose T1 (cores {1, 2}, the earlier deadline) requests preemption on core 1 and T2 (core {2}) requests it on core 2. If core 2 took T1, the head of the queue for it, T2 would wait for T1 while core 1 keeps running a task of a lower priority. With the recorded task, core 2 takes T2 and core 1 takes T1, whichever core handles its request first. An idle core that takes its next task by `get_next_task()` takes the recorded task first too. If the recorded task has already been taken by another core, the core takes the head of the queue.

A core holds one request. When a task of a higher priority requests preemption on a core that already holds the request of another task, that task loses its request. Another core that it can use may run a task of a lower priority, so `request_preemption()` requests preemption for it again. This applies to a task of any scheduler: an EDF task requests preemption only on the cores of its set, so it can replace the request of a PrioritizedFIFO task although another core runs a task of a lower priority. The same is done when the handler finds that the recorded EDF task no longer has a higher priority than the running task.

The core is chosen only by the priorities of the running tasks and the requests. Therefore, a task whose set is wide can request preemption on, or be taken by, the only core that another task can use, and that task then waits although the former could run on another core. The scheduler does not move a running task to resolve this.

`get_next()` pops the earliest-deadline task whose `cpu_set` contains the calling CPU (`pop_for_cpu`), so a task is only ever dequeued by a core within its set. This guarantees CPU affinity. CPU 0 (the primary core) is always excluded from `cpu_set` when a task is spawned. The `cpu_set` is normalized at spawn time by removing CPU 0 and out-of-range bits; if this leaves the set empty (for example an empty set, or one naming only CPU 0 or out-of-range cores), the task is not rejected but falls back to all worker cores (`1..num_cpu()`) with a warning.

Bookkeeping for sleeping workers uses two pieces of state. A single global counter (`NUM_CLUSTERED_TASKS_IN_QUEUE`) tracks how many tasks are queued across all clustered schedulers; it is maintained by the `ClusteredTask` RAII wrapper (incremented on enqueue, decremented exactly once on dequeue or drop) and lets `get_next_task()` skip the clustered schedulers entirely when it is zero. The per-CPU information — which CPUs actually have an eligible task queued — is not duplicated in counters: it is read directly from the run queue, whose B-tree root already maintains the OR of all queued affinities (`affinity_mask()`, O(1)). `wake_workers()` obtains this set via `Scheduler::queued_cpu_mask()` (unioned over all clustered schedulers by `clustered_queued_cpu_mask()`) and wakes exactly the cores that have an eligible clustered task.

A new clustered scheduler should use `ClusteredScheduler<O>` for the affinity-aware queue, `ClusteredTask` queue accounting, and `queued_cpu_mask()` implementation, and implement `ClusteredOrdering` to provide its scheduler type and ready-task ordering.
It must still be placed in the clustered prefix of `PRIORITY_LIST` and matched by `SchedulerType::is_clustered()`; the prefix requirement is enforced at compile time.

### Least Latest Finish Time (LLFT) Scheduler

The Least Latest Finish Time (LLFT) scheduler is implemented in [llft.rs](https://github.com/tier4/awkernel/blob/main/awkernel_async_lib/src/scheduler/llft.rs).
`SchedulerType::LLFT(relative_deadline, cpu_set)` schedules the **earliest** estimated
latest finish first. LLFT and EDF share the clustered queue and preemption implementation
in `clustered.rs`, but each has its own `ClusteredScheduler` instance and separate queue.
They use the same affinity normalization and wake-time tie-breaker. EDF has higher
scheduler priority; it wins when both policies have runnable work on the same worker.

For a released DAG job, the ordering key is its source tick target plus the node's
validated `TimingInfo::latest_finish()` offset, converted to microseconds by truncation.
The real job deadline is still stored in task information and remains the source release
plus the sink deadline, as in EDF. Overlapping jobs use the release of the job that the
node is processing. Standalone tasks use wake time plus their configured relative
deadline for both ordering and the real deadline.

A DAG wake without a released job or valid timing, or whose latest-finish key cannot be
represented, falls back to its real deadline as the ordering key.

### GEDF Scheduler

The Global Earliest Deadline First (GEDF) scheduler is implemented in [gedf.rs](https://github.com/tier4/awkernel/blob/main/awkernel_async_lib/src/scheduler/gedf.rs). `SchedulerType::GEDF(relative_deadline)` orders tasks as `SchedulerType::EDF(relative_deadline, CpuSet::all())` does, and every worker core can run every task. GEDF is independent of the clustered schedulers: it has its own run queue without CPU affinity, and it can be enabled without EDF and LLFT. Its scheduler priority is lower than those of EDF and LLFT.

The run queue is a `BinaryHeap<GEDFTask>` ordered by the absolute deadline, with the wake time as a tie-breaker. If the wake times are equal too, a sequence number keeps the order in which the tasks were pushed. The absolute deadline is `uptime + relative_deadline` for standalone tasks, and DAG tasks use `calculate_and_update_dag_deadline()`, as in EDF. A standalone task that has been preempted keeps its absolute deadline when it returns to the run queue, because it resumes the same job. The same deadline sets `PriorityInfo`, which becomes `MAX_TASK_PRIORITY - absolute_deadline`. An absolute deadline later than `MAX_TASK_PRIORITY` is clamped to it.

A woken task is always pushed into the run queue, and `request_preemption()` then requests preemption among all cores, as in PrioritizedFIFO.

### PrioritizedFIFO Scheduler

The PrioritizedFIFO scheduler is implemented in [prioritized_fifo.rs](https://github.com/tier4/awkernel/blob/main/awkernel_async_lib/src/scheduler/prioritized_fifo.rs). This scheduler provides fixed-priority scheduling where tasks are executed in First-In-First-Out order within each priority level.

The scheduler uses a `PriorityQueue<PrioritizedFIFOTask>` as its run queue. When a task is enqueued through `wake_task()`, the priority is extracted from `SchedulerType::PrioritizedFIFO(priority)` and used to insert the task into the priority queue. The get_next() method retrieves the task at the head of the highest-priority non-empty queue.

A woken task is always pushed into the run queue. The scheduler then requests preemption via `request_preemption()`, which evaluates all currently running tasks and determines if the newly awakened task should preempt any of them. If so, the scheduler records the request for the target CPU and sends an IPI to it. The task stays in the run queue, where an idle CPU can take it as well. Preemption requires a strictly higher priority: a task woken while an equal-priority task is running waits in the run queue behind it, so the FIFO order within a priority level also holds against running tasks. The same rule applies to the other schedulers and to the preemption handler itself (`do_preemption()`), which dequeues the task at the head of the run queues only if it has a strictly higher priority than the task running on that CPU at that time, except for the PrioritizedRR time-quantum rotation described below. A task that the handler does not take keeps its position in the run queue.

### PrioritizedRR Scheduler

The PrioritizedRR (Prioritized Round Robin) scheduler is implemented in [prioritized_rr.rs](https://github.com/tier4/awkernel/blob/main/awkernel_async_lib/src/scheduler/prioritized_rr.rs). This scheduler combines fixed-priority scheduling with time quantum enforcement to provide fair CPU time distribution.

The scheduler maintains a `PriorityQueue<PrioritizedRRTask>` similar to PrioritizedFIFO, but adds time quantum management with a default interval of 4ms (4,000 microseconds). The scheduler provides two preemption mechanisms: `request_preemption()`, which is shared by all schedulers, for priority-based preemption when tasks are awakened, and `invoke_preemption_tick()` for time quantum-based preemption.

The `invoke_preemption_tick()` method is called periodically on primary CPU to check if the currently running task has exceeded its time quantum. It compares the elapsed execution time against the configured interval. If the quantum is exceeded, it peeks at the next runnable task and, if its priority is at least that of the running task, requests preemption by sending an IPI. The tick dequeues nothing. `do_preemption()` on the target CPU checks the quantum of its running task by itself: once the quantum of a running PrioritizedRR task has expired, it lets the task at the head of the run queues take over on equal priority, which is the only case where equal priority preempts. This holds for a request sent by a wake path as well. If the next runnable task has a lower priority, it stays in the run queue, and the quantum of the running task is restarted, as it is when the run queues are empty. Panicked tasks are never taken that way. While a preemption requested earlier has not been handled on that CPU, the tick only sends the IPI again. The tick returns the time until the quantum expires, or the quantum itself after a request, and the primary CPU does not sleep beyond it while a task is queued.

### Panicked Scheduler

The Panicked scheduler is implemented in [panicked.rs](https://github.com/tier4/awkernel/blob/main/awkernel_async_lib/src/scheduler/panicked.rs). This scheduler handles tasks that have entered a panicked state and provides them with the lowest scheduling priority in the system. The scheduler uses a simple `VecDeque<Arc<Task>>` as its run queue, implementing basic FIFO ordering without any priority considerations.
