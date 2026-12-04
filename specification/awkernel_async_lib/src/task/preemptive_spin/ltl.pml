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
