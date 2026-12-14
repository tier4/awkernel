# Preemptive fixed-priority scheduler that ensures priorities

This is a SPIN model of the fully-preemptive fixed-priority scheduling of Awkernel.
It verifies that priority inversion does not occur, neither within a scheduler nor between schedulers, and that a task which is ready to run is never hidden from the CPUs.

## Targets

- [awkernel_async_lib/src/scheduler.rs](../../../../../awkernel_async_lib/src/scheduler.rs)
- [awkernel_async_lib/src/scheduler/prioritized_fifo.rs](../../../../../awkernel_async_lib/src/scheduler/prioritized_fifo.rs)
- [awkernel_async_lib/src/scheduler/clustered.rs](../../../../../awkernel_async_lib/src/scheduler/clustered.rs)
- [awkernel_async_lib/src/task/preempt.rs](../../../../../awkernel_async_lib/src/task/preempt.rs)
- [awkernel_async_lib/src/task.rs](../../../../../awkernel_async_lib/src/task.rs)

## Model

### Preemption

A woken task always goes to the run queue of its scheduler, so every CPU can take it.
The preemption IPI is only a hint that tells a CPU to examine the run queues again.

- `wake_task` pushes the task to its run queue and calls `request_preemption`, with the global mutex (`lock_global_wake_get_mutex`, `GLOBAL_WAKE_GET_MUTEX` in Awkernel) held.
- `request_preemption` chooses the CPU whose effective priority is the lowest. If the woken task has a higher priority than it, the task is recorded as the claim of the CPU, and the IPI is sent.
  - `claim[cpu]` is the highest priority for which a preemption was requested to the CPU and is not handled yet.
  - The effective priority of a CPU is the higher one of the running task and the claim. Therefore, two tasks woken in a row request preemption to different CPUs.
  - A CPU that runs no task is skipped, unless it holds a claim. Such a CPU has finished its task and has not chosen the next one yet. Its effective priority is the claim, because it takes the claimant, or the head of the run queues, when it chooses its next task. If it were skipped, a task woken in the meantime would not claim it, and could wait for a claimant of a lower priority (see `WORKLOAD=1` in [Scenarios](#scenarios)).
  - `ipi_pending[cpu]` represents the IPI that is sent and is not delivered yet.
- `interrupt_handler` clears the claim and takes the head of the run queues only if the head has a higher priority than the running task (`get_next_if_each_scheduler`), with the global mutex held. Otherwise, the head stays in the run queue and keeps its position.
- `scheduler_get_next` (`get_next_task` in Awkernel) clears the claim too, because the CPU examines all the run queues there.
- A worker thread that runs no task drops a delivered IPI, because it takes the next task from the run queues by itself.

### Schedulers

Each task has `scheduler_type` in `TaskInfo`, and there is a run queue for each scheduler type (`queue[SCHEDULER_TYPE_NUM]`).
`scheduler_get_next` and `interrupt_handler` examine the run queues in the order of the priority of the scheduler types.

`SCHED_TYPE_PATTERN` chooses the assignment of the scheduler types.
The lower the value of a scheduler type, the higher the priority.

| SCHED_TYPE_PATTERN | task 0 | task 1 | task 2 | task 3 |
|---|---|---|---|---|
| 0 | 0 | 0 | 0 | 0 |
| 1 | 0 | 0 | 0 | 1 |
| 2 | 0 | 0 | 1 | 1 |
| 3 | 0 | 1 | 1 | 1 |

### CPU Affinity

`AFFINITY_PATTERN` chooses whether the clustered schedulers are modeled, and the CPUs on which each task may run.
The default is 0.

- If `AFFINITY_PATTERN` is 0, no task has CPU affinity. The model is the one described above, and [clustered.pml](./clustered.pml) is not used.
- Otherwise, scheduler type 0 is a clustered scheduler (`ClusteredScheduler` in Awkernel), and the model of [clustered.pml](./clustered.pml) is used. A task of scheduler type 0 may run only on the CPUs of the table below. The tasks of the other scheduler types may run on every CPU, whatever the table says.

| AFFINITY_PATTERN | task 0 | task 1 | task 2 | task 3 |
|---|---|---|---|---|
| 1 | 0, 1 | 0, 1 | 0, 1 | 0, 1 |
| 2 | 0, 1 | 1 | 1 | 0 |
| 3 | 0 | 0, 1 | 1 | 0 |

With CPU affinity, the head of a run queue differs from CPU to CPU, so it matters which CPU takes which task.
Therefore, a claim records its claimant, that is, the task that made the claim (`Claimant` in Awkernel).

- `claim_victim` chooses the victim among the CPUs on which the woken task may run. `claim[cpu]` is the claimant, and `claim_queued[cpu]` tells whether the claimant is still in its run queue.
- If a claim replaces another claim, the claimant of the replaced claim is displaced, and `request_preemption` makes a claim for it again. This applies to the tasks of every scheduler type: a task without affinity is displaced by a clustered task that may run only on that CPU.
- A CPU takes the claimant of its claim before the head of the run queues, if the claimant is a clustered task (`get_claimed`, `get_claimed_if` in Awkernel). This applies to both `scheduler_get_next` and `interrupt_handler`.
- If `interrupt_handler` does not take the clustered claimant because it does not preempt the running task, a claim is made for the claimant again.
- When a task is taken out of its run queue, the claims of the task are invalidated (`invalidate_claims`), so that no CPU takes it twice.

### Scenarios

There are two CPUs and four tasks, and the smaller the task index, the higher the priority.
`WORKLOAD` chooses the scenario, which is defined in [future_mock.pml](./future_mock.pml). The default is 0.

`WORKLOAD=0` could cause the priority inversion presented in [this comment](https://github.com/tier4/awkernel/pull/255#issuecomment-2556669740).

1. `init` wakes task 3.
2. Task 3 wakes task 2, and blocks.
3. Task 2 wakes tasks 0 and 1 in an arbitrary order, and blocks. These wakes request preemption.
4. Tasks 0 and 1 unblock tasks 2 and 3, and terminate.
5. Tasks 2 and 3 terminate.

`WORKLOAD=1` lets a task wake while a CPU that holds a claim runs no task, as presented in [this comment](https://github.com/tier4/awkernel/pull/821#discussion_r4868264643).

1. `init` wakes task 3.
2. Task 3 wakes task 0, and terminates.
3. Task 0 wakes tasks 1 and 2 in an arbitrary order, and terminates. These wakes request preemption.
4. Tasks 1 and 2 terminate.

Task 3 can terminate after the first wake of step 3 has claimed its CPU and before the CPU handles the IPI.
The CPU then runs no task until it chooses its next task, and the second wake of step 3 can happen in the meantime.

### Abstractions

- Every scheduler type uses the same algorithm (`PrioritizedFIFOScheduler`).
- Priorities are compared by the task index (`TaskInfo.id`) instead of `combine_priority`. This is sound because a task with a larger index is never assigned to a scheduler type of a higher priority.
- The following are not modeled: the time quantum of `PrioritizedRRScheduler`, voluntary preemption, failure of creating a worker thread, and panic of a task.
- If `AFFINITY_PATTERN` is 0, the claimant of a claim is not modeled. Without affinity, every CPU sees the same head of the run queues, so it does not matter which CPU takes which task.
- If `AFFINITY_PATTERN` is 0, `need_preemption` of a task is kept in the model, but Awkernel no longer has it. It is only written, and no property refers to it. It is not written if the CPU of the claim runs no task.
- The run queue of the clustered scheduler is ordered by the task index, as the other run queues are. In Awkernel, it is ordered by the deadline or the laxity.

## Subjects to be Verified

The stable state below means that no task is within the waking processing (`waking[t] == 0`), no IPI is pending, and no interrupt handler is running.

| # | LTL | Kind | Property |
|---|---|---|---|
| 1 | `eventually_terminate` | liveness | All tasks are eventually terminated. |
| 2 | `eventually_prerequisites` | liveness | The stable state is reached infinitely often, that is, the waking processing including preemption is eventually completed. |
| 3 | `ensure_priority` | safety | In the stable state, if both CPUs run tasks, every running task has a higher priority than every task which is `Runnable` or `Preempted`. |
| 4 | `runnable_is_queued` | safety | A task which is `Runnable` or `Preempted` and is not within the waking processing is in its run queue. No CPU holds such a task where the other CPUs cannot take it, and a task whose preemption is not performed is never taken out of the run queue. |
| 5 | `claim_implies_ipi` | safety | If a CPU has a claim, the IPI to the CPU is pending or being handled, or the CPU runs no task. A claim never remains without the CPU examining the run queues again. |

If `AFFINITY_PATTERN` is not 0, the properties are as follows.

- `ensure_priority` takes CPU affinity into account for `AFFINITY_PATTERN` 2 and 3: in the stable state, if both CPUs run tasks, no CPU runs a task of a lower priority than a task which is `Runnable` or `Preempted` and may run on the CPU.
- `no_stranded_task` is added as property 6 (safety). In the stable state, if both CPUs run tasks, task 0 or 1 does not wait for a CPU that runs a task of a higher priority, while that task may run on the other CPU and the other CPU runs a task of a lower priority than the waiting task. It is defined only for `WORKLOAD=0` with `AFFINITY_PATTERN` 2 and 3 and `SCHED_TYPE_PATTERN=0` (see [Limitation](#limitation)), and it is what detects a CPU that does not take the claimant of its claim (see [Mutation Tests](#mutation-tests)).
- `safety` is the conjunction of all the safety properties (3, 4, 5, and 6 if defined), which are verified in one run to save time. Each of them can still be verified alone by its name.
- The safety properties are written as never claims instead of LTL formulas, because the LTL translator of Spin does not accept formulas of this size.

The model with CPU affinity also has an assertion, `assert_no_bypassed_task` in [clustered.pml](./clustered.pml).
When a CPU takes the claimant of its claim, no task of a higher priority that may run on the CPU and holds no claim on another CPU is in the run queues.
No CPU is going to take such a task for it, so it would wait for the claimant, although it could run on that CPU.
A task of a higher priority that holds a claim on another CPU is allowed, because that CPU takes it (the example of `Claimant` in Awkernel).
An assertion is checked in every run, whichever property `-N` selects.

`ensure_priority` does not detect this case.
The IPI sent for the claim is still pending when the CPU takes the claimant, so the state is not stable.
When the IPI is delivered, the task of the higher priority preempts the claimant, so the priority inversion is never observed in the stable state.
In Awkernel too, the claimant is dispatched only to be preempted by the pending IPI.

The properties are defined in [ltl.pml](./ltl.pml), and the variables only for the verification are defined in [for_verification.pml](./for_verification.pml).

## How to Verify

```
$ bash verify_all.bash
```

This verifies every property for every scenario and every pair of `AFFINITY_PATTERN` and `SCHED_TYPE_PATTERN`, 112 cases in total.
Each scenario has 56 cases: 5 properties for each of the 4 configurations without affinity, and `safety`, `eventually_prerequisites` and `eventually_terminate` for each of the 12 configurations with affinity.
The cases run one by one. It takes about 20 hours for `WORKLOAD=0`, and about 2 hours for `WORKLOAD=1`.
The environment variable `WORKLOADS` chooses the scenarios to verify.

```
$ WORKLOADS=1 bash verify_all.bash
```

A case is verified as follows.

```
$ spin -DWORKLOAD=0 -DAFFINITY_PATTERN=0 -DSCHED_TYPE_PATTERN=0 -a preemptive.pml
$ gcc -O3 -DCOLLAPSE -DVECTORSZ=5000 -DNFAIR=3 -o pan pan.c
$ ./pan -a -n -m30000 -N runnable_is_queued
```

A case of `WORKLOAD=0` requires up to 42 GB of memory, and a case of `WORKLOAD=1` up to 4 GB.
To prevent the verification from exhausting the memory, add `-DMEMLIM=<MB>` to the options of `gcc`, which makes `pan` stop at the limit.
`verify_all.bash` does it if the environment variable `MEMLIM` is set, and reports a case that stops at the limit as failed, because `pan` prints `errors: 0` for it too.

```
$ MEMLIM=48000 bash verify_all.bash
```

If an error is found, the counterexample is shown as follows.

```
$ spin -t -DWORKLOAD=0 -DAFFINITY_PATTERN=0 -DSCHED_TYPE_PATTERN=0 preemptive.pml
```

## Result

Every property holds for every scenario and every pair of `AFFINITY_PATTERN` and `SCHED_TYPE_PATTERN`.
Spin Version 6.5.2 was used, and `pan` was compiled with `-DMEMLIM` (48000 at most) in addition to the options above.

### `WORKLOAD=0`

#### Without CPU affinity (`AFFINITY_PATTERN=0`)

| SCHED_TYPE_PATTERN | LTL | errors | states stored | memory (MB) | time (s) |
|---|---|---|---|---|---|
| 0 | `eventually_terminate` | 0 | 1.691e+08 | 13929 | 1280 |
| 0 | `eventually_prerequisites` | 0 | 3.133e+08 | 23268 | 2090 |
| 0 | `ensure_priority` | 0 | 1.757e+08 | 14376 | 628 |
| 0 | `runnable_is_queued` | 0 | 1.757e+08 | 14376 | 638 |
| 0 | `claim_implies_ipi` | 0 | 1.757e+08 | 14376 | 628 |
| 1 | `eventually_terminate` | 0 | 1.794e+08 | 14599 | 1350 |
| 1 | `eventually_prerequisites` | 0 | 3.311e+08 | 24419 | 2250 |
| 1 | `ensure_priority` | 0 | 1.860e+08 | 15046 | 670 |
| 1 | `runnable_is_queued` | 0 | 1.860e+08 | 15046 | 676 |
| 1 | `claim_implies_ipi` | 0 | 1.860e+08 | 15046 | 662 |
| 2 | `eventually_terminate` | 0 | 1.873e+08 | 15117 | 1400 |
| 2 | `eventually_prerequisites` | 0 | 3.455e+08 | 25362 | 2320 |
| 2 | `ensure_priority` | 0 | 1.939e+08 | 15566 | 684 |
| 2 | `runnable_is_queued` | 0 | 1.939e+08 | 15566 | 690 |
| 2 | `claim_implies_ipi` | 0 | 1.939e+08 | 15566 | 699 |
| 3 | `eventually_terminate` | 0 | 1.881e+08 | 15176 | 1410 |
| 3 | `eventually_prerequisites` | 0 | 3.472e+08 | 25475 | 2270 |
| 3 | `ensure_priority` | 0 | 1.948e+08 | 15624 | 695 |
| 3 | `runnable_is_queued` | 0 | 1.948e+08 | 15624 | 709 |
| 3 | `claim_implies_ipi` | 0 | 1.948e+08 | 15624 | 703 |

The output for `SCHED_TYPE_PATTERN=0` and `runnable_is_queued` is as follows.

```
(Spin Version 6.5.2 -- 6 December 2019)
        + Partial Order Reduction
        + Compression

Full statespace search for:
        never claim             + (runnable_is_queued)
        assertion violations    + (if within scope of claim)
        acceptance   cycles     + (fairness disabled)
        invalid end states      - (disabled by never claim)

State-vector 992 byte, depth reached 2400, errors: 0
1.7569786e+08 states, stored
1.730943e+08 states, matched
3.4879216e+08 transitions (= stored+matched)
 68740464 atomic steps
hash conflicts: 1.3146405e+08 (resolved)

Stats on memory usage (in Megabytes):
172250.179      equivalent memory usage for states (stored*(State-vector + overhead))
12327.538       actual memory usage for states (compression: 7.16%)
                state-vector as stored = 38 byte + 36 byte overhead
 2048.000       memory used for hash table (-w28)
    1.831       memory used for DFS stack (-m30000)
    1.493       memory lost to fragmentation
14376.156       total actual memory usage

pan: elapsed time 638 seconds
pan: rate 275591.52 states/second
```

#### With CPU affinity

| AFFINITY_PATTERN | SCHED_TYPE_PATTERN | LTL | errors | states stored | memory (MB) | time (s) |
|---|---|---|---|---|---|---|
| 1 | 0 | `safety` | 0 | 2.248e+08 | 17612 | 931 |
| 1 | 0 | `eventually_prerequisites` | 0 | 4.029e+08 | 37137 | 3210 |
| 1 | 0 | `eventually_terminate` | 0 | 2.167e+08 | 17071 | 1960 |
| 1 | 1 | `safety` | 0 | 2.379e+08 | 18468 | 996 |
| 1 | 1 | `eventually_prerequisites` | 0 | 4.255e+08 | 38610 | 3420 |
| 1 | 1 | `eventually_terminate` | 0 | 2.298e+08 | 17926 | 2070 |
| 1 | 2 | `safety` | 0 | 2.454e+08 | 18957 | 1030 |
| 1 | 2 | `eventually_prerequisites` | 0 | 4.398e+08 | 39555 | 3500 |
| 1 | 2 | `eventually_terminate` | 0 | 2.374e+08 | 18425 | 2180 |
| 1 | 3 | `safety` | 0 | 2.653e+08 | 20247 | 1110 |
| 1 | 3 | `eventually_prerequisites` | 0 | 4.755e+08 | 41827 | 3800 |
| 1 | 3 | `eventually_terminate` | 0 | 2.565e+08 | 19670 | 2320 |
| 2 | 0 | `safety` | 0 | 5.212e+06 | 460 | 18 |
| 2 | 0 | `eventually_prerequisites` | 0 | 8.686e+06 | 672 | 58 |
| 2 | 0 | `eventually_terminate` | 0 | 5.088e+06 | 453 | 42 |
| 2 | 1 | `safety` | 0 | 1.674e+07 | 1222 | 60 |
| 2 | 1 | `eventually_prerequisites` | 0 | 2.797e+07 | 2422 | 192 |
| 2 | 1 | `eventually_terminate` | 0 | 1.623e+07 | 1189 | 134 |
| 2 | 2 | `safety` | 0 | 1.622e+08 | 13233 | 642 |
| 2 | 2 | `eventually_prerequisites` | 0 | 2.905e+08 | 21456 | 2130 |
| 2 | 2 | `eventually_terminate` | 0 | 1.571e+08 | 12903 | 1320 |
| 2 | 3 | `safety` | 0 | 2.653e+08 | 20247 | 1060 |
| 2 | 3 | `eventually_prerequisites` | 0 | 4.755e+08 | 41827 | 3600 |
| 2 | 3 | `eventually_terminate` | 0 | 2.565e+08 | 19670 | 2220 |
| 3 | 0 | `safety` | 0 | 1.399e+07 | 1018 | 52 |
| 3 | 0 | `eventually_prerequisites` | 0 | 2.500e+07 | 2193 | 188 |
| 3 | 0 | `eventually_terminate` | 0 | 1.372e+07 | 1001 | 118 |
| 3 | 1 | `safety` | 0 | 3.376e+07 | 2387 | 131 |
| 3 | 1 | `eventually_prerequisites` | 0 | 6.007e+07 | 4570 | 443 |
| 3 | 1 | `eventually_terminate` | 0 | 3.277e+07 | 2820 | 278 |
| 3 | 2 | `safety` | 0 | 2.058e+08 | 16300 | 836 |
| 3 | 2 | `eventually_prerequisites` | 0 | 3.709e+08 | 27033 | 2880 |
| 3 | 2 | `eventually_terminate` | 0 | 1.995e+08 | 15888 | 1730 |
| 3 | 3 | `safety` | 0 | 2.067e+08 | 16360 | 847 |
| 3 | 3 | `eventually_prerequisites` | 0 | 3.732e+08 | 35201 | 2940 |
| 3 | 3 | `eventually_terminate` | 0 | 2.004e+08 | 15950 | 1750 |

### `WORKLOAD=1`

#### Without CPU affinity (`AFFINITY_PATTERN=0`)

| SCHED_TYPE_PATTERN | LTL | errors | states stored | memory (MB) | time (s) |
|---|---|---|---|---|---|
| 0 | `eventually_terminate` | 0 | 1.900e+07 | 1853 | 141 |
| 0 | `eventually_prerequisites` | 0 | 3.360e+07 | 2757 | 208 |
| 0 | `ensure_priority` | 0 | 2.008e+07 | 1424 | 66 |
| 0 | `runnable_is_queued` | 0 | 2.008e+07 | 1424 | 67 |
| 0 | `claim_implies_ipi` | 0 | 2.008e+07 | 1424 | 68 |
| 1 | `eventually_terminate` | 0 | 2.008e+07 | 1920 | 145 |
| 1 | `eventually_prerequisites` | 0 | 3.535e+07 | 2865 | 228 |
| 1 | `ensure_priority` | 0 | 2.117e+07 | 1492 | 69 |
| 1 | `runnable_is_queued` | 0 | 2.117e+07 | 1492 | 68 |
| 1 | `claim_implies_ipi` | 0 | 2.117e+07 | 1492 | 68 |
| 2 | `eventually_terminate` | 0 | 2.109e+07 | 1983 | 153 |
| 2 | `eventually_prerequisites` | 0 | 3.700e+07 | 2969 | 225 |
| 2 | `ensure_priority` | 0 | 2.217e+07 | 1555 | 71 |
| 2 | `runnable_is_queued` | 0 | 2.217e+07 | 1555 | 73 |
| 2 | `claim_implies_ipi` | 0 | 2.217e+07 | 1555 | 73 |
| 3 | `eventually_terminate` | 0 | 2.128e+07 | 1995 | 156 |
| 3 | `eventually_prerequisites` | 0 | 3.736e+07 | 2992 | 228 |
| 3 | `ensure_priority` | 0 | 2.236e+07 | 1567 | 73 |
| 3 | `runnable_is_queued` | 0 | 2.236e+07 | 1567 | 74 |
| 3 | `claim_implies_ipi` | 0 | 2.236e+07 | 1567 | 73 |

#### With CPU affinity

| AFFINITY_PATTERN | SCHED_TYPE_PATTERN | LTL | errors | states stored | memory (MB) | time (s) |
|---|---|---|---|---|---|---|
| 1 | 0 | `safety` | 0 | 2.831e+07 | 1933 | 106 |
| 1 | 0 | `eventually_prerequisites` | 0 | 4.773e+07 | 3632 | 334 |
| 1 | 0 | `eventually_terminate` | 0 | 2.682e+07 | 2336 | 228 |
| 1 | 1 | `safety` | 0 | 2.985e+07 | 2028 | 113 |
| 1 | 1 | `eventually_prerequisites` | 0 | 5.024e+07 | 3787 | 351 |
| 1 | 1 | `eventually_terminate` | 0 | 2.835e+07 | 2431 | 240 |
| 1 | 2 | `safety` | 0 | 3.058e+07 | 2072 | 118 |
| 1 | 2 | `eventually_prerequisites` | 0 | 5.137e+07 | 3856 | 365 |
| 1 | 2 | `eventually_terminate` | 0 | 2.912e+07 | 2478 | 246 |
| 1 | 3 | `safety` | 0 | 3.047e+07 | 2066 | 114 |
| 1 | 3 | `eventually_prerequisites` | 0 | 5.141e+07 | 3858 | 357 |
| 1 | 3 | `eventually_terminate` | 0 | 2.903e+07 | 2473 | 242 |
| 2 | 0 | `safety` | 0 | 9.438e+05 | 194 | 3 |
| 2 | 0 | `eventually_prerequisites` | 0 | 1.597e+06 | 234 | 11 |
| 2 | 0 | `eventually_terminate` | 0 | 9.185e+05 | 192 | 8 |
| 2 | 1 | `safety` | 0 | 8.149e+06 | 650 | 29 |
| 2 | 1 | `eventually_prerequisites` | 0 | 1.323e+07 | 964 | 86 |
| 2 | 1 | `eventually_terminate` | 0 | 7.848e+06 | 631 | 64 |
| 2 | 2 | `safety` | 0 | 1.562e+07 | 1126 | 56 |
| 2 | 2 | `eventually_prerequisites` | 0 | 2.597e+07 | 2262 | 180 |
| 2 | 2 | `eventually_terminate` | 0 | 1.495e+07 | 1084 | 126 |
| 2 | 3 | `safety` | 0 | 3.047e+07 | 2066 | 115 |
| 2 | 3 | `eventually_prerequisites` | 0 | 5.141e+07 | 3858 | 362 |
| 2 | 3 | `eventually_terminate` | 0 | 2.903e+07 | 2473 | 246 |
| 3 | 0 | `safety` | 0 | 1.092e+06 | 202 | 4 |
| 3 | 0 | `eventually_prerequisites` | 0 | 1.828e+06 | 247 | 12 |
| 3 | 0 | `eventually_terminate` | 0 | 1.059e+06 | 200 | 9 |
| 3 | 1 | `safety` | 0 | 7.218e+06 | 592 | 26 |
| 3 | 1 | `eventually_prerequisites` | 0 | 1.192e+07 | 882 | 81 |
| 3 | 1 | `eventually_terminate` | 0 | 6.912e+06 | 573 | 58 |
| 3 | 2 | `safety` | 0 | 1.139e+07 | 863 | 41 |
| 3 | 2 | `eventually_prerequisites` | 0 | 1.914e+07 | 1343 | 133 |
| 3 | 2 | `eventually_terminate` | 0 | 1.085e+07 | 829 | 91 |
| 3 | 3 | `safety` | 0 | 1.139e+07 | 863 | 41 |
| 3 | 3 | `eventually_prerequisites` | 0 | 1.923e+07 | 1349 | 133 |
| 3 | 3 | `eventually_terminate` | 0 | 1.086e+07 | 830 | 90 |

In both scenarios, for `AFFINITY_PATTERN=2` and `SCHED_TYPE_PATTERN=3`, the only clustered task is task 0, which may run on both CPUs, so the state space is the same as that of `AFFINITY_PATTERN=1`.

## Limitation

A running task is never moved to another CPU to make room for a task of a lower priority.
Therefore, a task whose affinity is wide can occupy the only CPU on which another task may run: it makes a claim to that CPU, or that CPU takes it from the run queue when the CPU becomes idle.
The latter task then waits, although the former could run on another CPU that runs a task of a lower priority than both.
`ensure_priority` allows this, because the waiting task has a lower priority than the task on every CPU on which it may run.

`no_stranded_task` states that this does not happen to tasks 0 and 1 in `WORKLOAD=0`, and it is verified only for `AFFINITY_PATTERN` 2 and 3 with `SCHED_TYPE_PATTERN=0`, where the affinity leaves no choice of the CPU to the tasks that are preempted.
It is not a property of the scheduler in general. For example, it is violated for `AFFINITY_PATTERN=2` with `SCHED_TYPE_PATTERN=1`, where task 3 may run on both CPUs.
It is not verified for `WORKLOAD=1` either. For `AFFINITY_PATTERN=2` with `SCHED_TYPE_PATTERN=0`, task 0 may run on both CPUs, and CPU 1 can take it when the CPU is idle.
Tasks 1 and 2, which may run only on CPU 1, then wait for task 0, while CPU 0 runs task 3.
The same limitation exists in Awkernel.

## Mutation Tests

To confirm that properties 4 and 5 detect errors, the model was broken on purpose, and a counterexample was found for each of the following.

| Mutation | Violated property |
|---|---|
| `interrupt_handler` removes the head of the run queue even if the head does not preempt the running task. | `runnable_is_queued` |
| `interrupt_handler` does not clear the claim. | `claim_implies_ipi` |

The following mutation is not detected: no property is violated for `SCHED_TYPE_PATTERN=0`.

| Mutation | Verified properties |
|---|---|
| `scheduler_get_next` does not clear the claim. | `claim_implies_ipi`, `runnable_is_queued`, `ensure_priority` |

In the scenario, a claim that `scheduler_get_next` leaves is cleared by `interrupt_handler` afterwards, or remains only on a CPU that runs no task anymore.
Therefore, the model does not verify that `scheduler_get_next` needs to clear the claim.

For the model with CPU affinity, the following mutations are built into [clustered.pml](./clustered.pml), and a counterexample was found for each of them.

| Option of `spin` | Mutation | Configuration | Violated property |
|---|---|---|---|
| `-DMUTANT_NO_CLAIMANT` | A CPU takes the head of the run queues instead of the claimant of its claim. | `WORKLOAD=0`, `AFFINITY_PATTERN=2`, `SCHED_TYPE_PATTERN=0` | `no_stranded_task` |
| `-DMUTANT_NO_REREQUEST` | A claimant that loses its claim does not request preemption again. | `WORKLOAD=0`, `AFFINITY_PATTERN=3`, `SCHED_TYPE_PATTERN=0` | `ensure_priority` |
| `-DMUTANT_IDLE_CLAIM_IGNORED` | `claim_victim` skips a CPU that runs no task even if the CPU holds a claim. | `WORKLOAD=1`, `AFFINITY_PATTERN=1`, `SCHED_TYPE_PATTERN=0` | `assert_no_bypassed_task` |

`-DMUTANT_IDLE_CLAIM_IGNORED` is also detected for `WORKLOAD=1` with `AFFINITY_PATTERN` 2 and 3 and `SCHED_TYPE_PATTERN=1`.
No other property detects it, for the reason described in [Subjects to be Verified](#subjects-to-be-verified).
