#if AFFINITY_PATTERN == 0

ltl eventually_terminate {
	<> (num_terminated == TASK_NUM)
}

ltl eventually_prerequisites {
	[]<>
	(waking[0] == 0 && waking[1] == 0 && waking[2] == 0 && waking[3] == 0 &&
	!ipi_pending[0] && !ipi_pending[1] && 
	!handling_interrupt[0] && !handling_interrupt[1] && !handling_interrupt[2] && !handling_interrupt[3])
}

ltl ensure_priority {
	[]
	((waking[0] == 0 && waking[1] == 0 && waking[2] == 0 && waking[3] == 0 &&
	!ipi_pending[0] && RUNNING[0] != - 1 && RUNNING[0] != runnable_preempted_highest_priority && 
	!ipi_pending[1] && RUNNING[1] != - 1 && RUNNING[1] != runnable_preempted_highest_priority && 
	!handling_interrupt[0] && !handling_interrupt[1] && !handling_interrupt[2] && !handling_interrupt[3])
	-> (running_lowest_priority < runnable_preempted_highest_priority))
}

// A task that is ready to run and is not within the waking processing is in its run queue,
// i.e., no CPU holds a ready task where the other CPUs cannot take it.
#define ready_is_queued(t) ((waking[t] == 0 && (tasks[t].state == Runnable || tasks[t].state == Preempted)) -> queued[t])

ltl runnable_is_queued {
	[] (ready_is_queued(0) && ready_is_queued(1) && ready_is_queued(2) && ready_is_queued(3))
}

// A claim on a CPU is always going to be cleared by that CPU:
// the preemption IPI is on the way, the CPU is handling it, or the CPU runs no task and takes the next task by itself.
#define claim_is_handled(c) ((claim[c] != - 1) -> (ipi_pending[c] || handling_ipi[c] || RUNNING[c] == - 1))

ltl claim_implies_ipi {
	[] (claim_is_handled(0) && claim_is_handled(1))
}

#else// AFFINITY_PATTERN > 0

// The properties for the model of the clustered schedulers.

// No task is within the waking processing, no IPI is pending, and no interrupt handler is running.
#define stable (waking[0] == 0 && waking[1] == 0 && waking[2] == 0 && waking[3] == 0 && \
	!ipi_pending[0] && !ipi_pending[1] && \
	!handling_interrupt[0] && !handling_interrupt[1] && !handling_interrupt[2] && !handling_interrupt[3])

// `->` is not an operator of expressions outside LTL formulas.
#define implies(a,b) (!(a) || (b))

#define both_running (RUNNING[0] != - 1 && RUNNING[1] != - 1)

// Task t is ready to run.
#define ready(t) (tasks[t].state == Runnable || tasks[t].state == Preempted)

// Whether task t may run on CPU c. t must be a literal.
#define CAN(t,c) (!is_clustered(t) || AFF##t##_##c == 1)

#if AFFINITY_PATTERN == 1
// Every clustered task may run on every CPU, so the priorities are compared among all the tasks as in the model without affinity.
#define P_ENSURE_PRIORITY \
	implies(stable && both_running && \
	RUNNING[0] != runnable_preempted_highest_priority && RUNNING[1] != runnable_preempted_highest_priority, \
	running_lowest_priority < runnable_preempted_highest_priority)
#else
// CPU c does not run a task of a lower priority than task t, which is ready to run and may run on the CPU.
#define no_inversion(t,c) (!(ready(t) && CAN(t,c) && RUNNING[c] != t) || RUNNING[c] < t)

#define P_ENSURE_PRIORITY \
	implies(stable && both_running, \
	no_inversion(0,0) && no_inversion(0,1) && no_inversion(1,0) && no_inversion(1,1) && \
	no_inversion(2,0) && no_inversion(2,1) && no_inversion(3,0) && no_inversion(3,1))
#endif

#define ready_is_queued(t) implies(waking[t] == 0 && ready(t),queued[t])
#define P_RUNNABLE_IS_QUEUED (ready_is_queued(0) && ready_is_queued(1) && ready_is_queued(2) && ready_is_queued(3))

#define claim_is_handled(c) implies(claim[c] != - 1,ipi_pending[c] || handling_ipi[c] || RUNNING[c] == - 1)
#define P_CLAIM_IMPLIES_IPI (claim_is_handled(0) && claim_is_handled(1))

// The task that CPU c runs may run on CPU o too.
#define running_can_move(c,o) ((RUNNING[c] == 0 && CAN(0,o)) || (RUNNING[c] == 1 && CAN(1,o)) || \
	(RUNNING[c] == 2 && CAN(2,o)) || (RUNNING[c] == 3 && CAN(3,o)))

// Task t is stranded on CPU c: t is ready to run and waits for CPU c, which runs a task of a higher priority,
// although that task could run on CPU o, which runs a task of a lower priority than t.
#define stranded(t,c,o) (ready(t) && CAN(t,c) && RUNNING[c] != - 1 && RUNNING[c] < t && \
	running_can_move(c,o) && RUNNING[o] > t)

// Tasks 0 and 1 are the tasks that are woken in a row and request preemption in WORKLOAD=0.
#define P_NO_STRANDED_TASK \
	implies(stable && both_running, \
	!stranded(0,0,1) && !stranded(0,1,0) && !stranded(1,0,1) && !stranded(1,1,0))

ltl eventually_terminate {
	<> (num_terminated == TASK_NUM)
}

ltl eventually_prerequisites {
	[]<> stable
}

// The safety properties below are written as never claims, because the translator of LTL formulas of Spin
// does not accept formulas of this size. always(name,p) is the never claim of `[] p`:
// the claim reaches its end, which is a violation, if p does not hold in a state.
#define always(name,p) never name { do :: !(p) -> break :: else od }

always(ensure_priority,P_ENSURE_PRIORITY)

always(runnable_is_queued,P_RUNNABLE_IS_QUEUED)

always(claim_implies_ipi,P_CLAIM_IMPLIES_IPI)

// no_stranded_task holds only if the affinity fixes the CPU of every task that is preempted (see README).
// It is defined only for WORKLOAD=0: in WORKLOAD=1, task 0 may run on both CPUs for AFFINITY_PATTERN=2,
// and it can run on CPU 1, the only CPU of tasks 1 and 2, while CPU 0 runs task 3.
#if WORKLOAD == 0 && AFFINITY_PATTERN >= 2 && SCHED_TYPE_PATTERN == 0
always(no_stranded_task,P_NO_STRANDED_TASK)

// All the safety properties. They are verified in one run.
always(safety,(P_ENSURE_PRIORITY && P_RUNNABLE_IS_QUEUED && P_CLAIM_IMPLIES_IPI && P_NO_STRANDED_TASK))
#else
always(safety,(P_ENSURE_PRIORITY && P_RUNNABLE_IS_QUEUED && P_CLAIM_IMPLIES_IPI))
#endif

#endif// AFFINITY_PATTERN
