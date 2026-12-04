# Preemptive fixed-priority scheduler that ensures priorities

This is a SPIN model of the fully-preemptive fixed-priority scheduling of Awkernel.
It verifies that priority inversion does not occur, neither within a scheduler nor between schedulers, and that a task which is ready to run is never hidden from the CPUs.

## Targets

- [awkernel_async_lib/src/scheduler.rs](../../../../../awkernel_async_lib/src/scheduler.rs)
- [awkernel_async_lib/src/scheduler/prioritized_fifo.rs](../../../../../awkernel_async_lib/src/scheduler/prioritized_fifo.rs)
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

### Scenario

There are two CPUs and four tasks, and the smaller the task index, the higher the priority.
The scenario could cause the priority inversion presented in [this comment](https://github.com/tier4/awkernel/pull/255#issuecomment-2556669740).

1. `init` wakes task 3.
2. Task 3 wakes task 2, and blocks.
3. Task 2 wakes tasks 0 and 1 in an arbitrary order, and blocks. These wakes request preemption.
4. Tasks 0 and 1 unblock tasks 2 and 3, and terminate.
5. Tasks 2 and 3 terminate.

### Abstractions

- Every scheduler type uses the same algorithm (`PrioritizedFIFOScheduler`).
- Priorities are compared by the task index (`TaskInfo.id`) instead of `combine_priority`. This is sound because a task with a larger index is never assigned to a scheduler type of a higher priority.
- The following are not modeled: the time quantum of `PrioritizedRRScheduler`, CPU affinity of the clustered schedulers, voluntary preemption, failure of creating a worker thread, and panic of a task.

## Subjects to be Verified

The stable state below means that no task is within the waking processing (`waking[t] == 0`), no IPI is pending, and no interrupt handler is running.

| # | LTL | Kind | Property |
|---|---|---|---|
| 1 | `eventually_terminate` | liveness | All tasks are eventually terminated. |
| 2 | `eventually_prerequisites` | liveness | The stable state is reached infinitely often, that is, the waking processing including preemption is eventually completed. |
| 3 | `ensure_priority` | safety | In the stable state, if both CPUs run tasks, every running task has a higher priority than every task which is `Runnable` or `Preempted`. |
| 4 | `runnable_is_queued` | safety | A task which is `Runnable` or `Preempted` and is not within the waking processing is in its run queue. No CPU holds such a task where the other CPUs cannot take it, and a task whose preemption is not performed is never taken out of the run queue. |
| 5 | `claim_implies_ipi` | safety | If a CPU has a claim, the IPI to the CPU is pending or being handled, or the CPU runs no task. A claim never remains without the CPU examining the run queues again. |

The properties are defined in [ltl.pml](./ltl.pml), and the variables only for the verification are defined in [for_verification.pml](./for_verification.pml).

## How to Verify

```
$ bash verify_all.bash
```

This verifies every property for every `SCHED_TYPE_PATTERN`, 20 cases in total.
A case is verified as follows.

```
$ spin -DSCHED_TYPE_PATTERN=0 -a preemptive.pml
$ gcc -O3 -DCOLLAPSE -DVECTORSZ=5000 -DNFAIR=3 -o pan pan.c
$ ./pan -a -n -m30000 -N runnable_is_queued
```

A case requires up to 26 GB of memory.
To prevent the verification from exhausting the memory, add `-DMEMLIM=<MB>` to the options of `gcc`, which makes `pan` stop at the limit.

If an error is found, the counterexample is shown as follows.

```
$ spin -t -DSCHED_TYPE_PATTERN=0 preemptive.pml
```

## Result

Every property holds for every `SCHED_TYPE_PATTERN`.
Spin Version 6.5.2 was used, and `pan` was compiled with `-DMEMLIM=48000` in addition to the options above.

| SCHED_TYPE_PATTERN | LTL | errors | states stored | memory (MB) | time (s) |
|---|---|---|---|---|---|
| 0 | `eventually_terminate` | 0 | 1.692e+08 | 13922 | 1220 |
| 0 | `eventually_prerequisites` | 0 | 3.136e+08 | 23248 | 2010 |
| 0 | `ensure_priority` | 0 | 1.758e+08 | 14355 | 610 |
| 0 | `runnable_is_queued` | 0 | 1.758e+08 | 14355 | 623 |
| 0 | `claim_implies_ipi` | 0 | 1.758e+08 | 14355 | 614 |
| 1 | `eventually_terminate` | 0 | 1.795e+08 | 14591 | 1300 |
| 1 | `eventually_prerequisites` | 0 | 3.314e+08 | 24398 | 2120 |
| 1 | `ensure_priority` | 0 | 1.861e+08 | 15025 | 650 |
| 1 | `runnable_is_queued` | 0 | 1.861e+08 | 15025 | 645 |
| 1 | `claim_implies_ipi` | 0 | 1.861e+08 | 15025 | 647 |
| 2 | `eventually_terminate` | 0 | 1.874e+08 | 15110 | 1360 |
| 2 | `eventually_prerequisites` | 0 | 3.458e+08 | 25340 | 2210 |
| 2 | `ensure_priority` | 0 | 1.940e+08 | 15543 | 675 |
| 2 | `runnable_is_queued` | 0 | 1.940e+08 | 15543 | 674 |
| 2 | `claim_implies_ipi` | 0 | 1.940e+08 | 15543 | 671 |
| 3 | `eventually_terminate` | 0 | 1.883e+08 | 15168 | 1360 |
| 3 | `eventually_prerequisites` | 0 | 3.475e+08 | 25453 | 2240 |
| 3 | `ensure_priority` | 0 | 1.949e+08 | 15602 | 677 |
| 3 | `runnable_is_queued` | 0 | 1.949e+08 | 15602 | 674 |
| 3 | `claim_implies_ipi` | 0 | 1.949e+08 | 15602 | 680 |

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

State-vector 992 byte, depth reached 2390, errors: 0
1.75845e+08 states, stored
1.732459e+08 states, matched
3.490909e+08 transitions (= stored+matched)
 68803232 atomic steps
hash conflicts: 1.317147e+08 (resolved)

Stats on memory usage (in Megabytes):
172394.426      equivalent memory usage for states (stored*(State-vector + overhead))
12306.668       actual memory usage for states (compression: 7.14%)
                state-vector as stored = 37 byte + 36 byte overhead
 2048.000       memory used for hash table (-w28)
    1.831       memory used for DFS stack (-m30000)
    1.604       memory lost to fragmentation
14355.175       total actual memory usage

pan: elapsed time 623 seconds
pan: rate 282200.86 states/second
```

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
