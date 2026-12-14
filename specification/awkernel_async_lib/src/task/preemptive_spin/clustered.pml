/*
* The model of the clustered schedulers, which is used if AFFINITY_PATTERN > 0.
*
* The tasks of scheduler type 0 are clustered tasks: each of them has a set of CPUs it may run on,
* and the CPU that it claimed takes it before the head of the run queues (Claimant in awkernel_async_lib/src/scheduler.rs).
* The tasks of the other scheduler types have no affinity, and a CPU takes the head of their run queues.
* A task of any scheduler type that loses its claim requests preemption again.
*/

#define is_clustered(t) (tasks[t].scheduler_type == 0)

// AFF<t>_<c> is 1 if task <t> may run on CPU <c> when it is a clustered task.
#if AFFINITY_PATTERN==1
#define AFF0_0 1
#define AFF0_1 1
#define AFF1_0 1
#define AFF1_1 1
#define AFF2_0 1
#define AFF2_1 1
#define AFF3_0 1
#define AFF3_1 1
#elif AFFINITY_PATTERN==2
#define AFF0_0 1
#define AFF0_1 1
#define AFF1_0 0
#define AFF1_1 1
#define AFF2_0 0
#define AFF2_1 1
#define AFF3_0 1
#define AFF3_1 0
#elif AFFINITY_PATTERN==3
#define AFF0_0 1
#define AFF0_1 0
#define AFF1_0 1
#define AFF1_1 1
#define AFF2_0 0
#define AFF2_1 1
#define AFF3_0 1
#define AFF3_1 0
#endif

#define affinity_cpu0(t) ((t) == 0 -> AFF0_0 : ((t) == 1 -> AFF1_0 : ((t) == 2 -> AFF2_0 : AFF3_0)))
#define affinity_cpu1(t) ((t) == 0 -> AFF0_1 : ((t) == 1 -> AFF1_1 : ((t) == 2 -> AFF2_1 : AFF3_1)))

// Whether task t may run on CPU c.
#define can_run(t,c) (!is_clustered(t) || ((c) == 0 -> affinity_cpu0(t) : affinity_cpu1(t)))

// claim_queued[cpu] is true if the claim on the CPU has a claimant, and the entry of the claimant is still in its run queue.
// In Awkernel, this is whether the key of the claimant is found in the run queue.
// A task that is dequeued and woken again gets another key, so its old claim stays false.
bool claim_queued[CPU_NUM] = false

// The entry of the task has left its run queue, so the claims made for it are stale.
// This must be called in d_step.
inline invalidate_claims(ic_task) {
	byte ic_i;
	for (ic_i : 0 .. CPU_NUM - 1) {
		if
		:: claim[ic_i] == ic_task -> claim_queued[ic_i] = false
		:: else
		fi
	}
}

/* awkernel_async_lib::scheduler::claim_victim()*/ 
// `displaced` is the task whose claim was replaced, -1 otherwise.
inline claim_victim(tid,task,task_queued,displaced,displaced_queued) {
	short lp_ref;short lp_cpu_id;bool already_running;
	atomic{
		printf("claim_victim(): task = %d\n",task);
		lp_ref = - 1;lp_cpu_id = - 1;already_running = false;
		displaced = - 1;displaced_queued = false;
	}
	
	short tasks_running[CPU_NUM];byte c_i;
	for (c_i : 0 .. CPU_NUM - 1) {
		tasks_running[c_i] = RUNNING[c_i];
	}
	
	// If the task has already been running, preempt is not required.
	for (c_i : 0 .. CPU_NUM - 1) {
		if
		:: tasks_running[c_i] == task -> already_running = true
		:: else
		fi
	}
	
	// Find the CPU whose task has the lowest priority among the CPUs the task may run on.
	// A CPU with a claim counts as running the task of the claimed priority.
	// This holds even if the CPU runs no task, because it takes the claimant first when it chooses its next task.
	// An idle CPU without a claim is skipped.
	short reference_task;
	for (c_i : 0 .. CPU_NUM - 1) {
		if
#ifdef MUTANT_IDLE_CLAIM_IGNORED
		:: tasks_running[c_i] == - 1 || !can_run(task,c_i) -> skip
#else
		:: (tasks_running[c_i] == - 1 && claim[c_i] == - 1) || !can_run(task,c_i) -> skip
#endif
		:: else ->
			if
			:: tasks_running[c_i] == - 1 -> reference_task = claim[c_i]
			:: tasks_running[c_i] != - 1 && claim[c_i] != - 1 -> min(tasks_running[c_i],claim[c_i],reference_task)
			:: else -> reference_task = tasks_running[c_i]
			fi
			
			if
			:: reference_task > lp_ref -> 
				lp_ref = reference_task;
				lp_cpu_id = c_i;
			:: else
			fi
		fi
	}
	
	if
	:: !already_running && task < lp_ref -> // If lp_ref is - 1,preemption will not be requested.
		d_step{
			printf("claim_victim() send IPI: hp_task = %d,lp_cpu_id = %d,replaced claim = %d\n",task,lp_cpu_id,claim[lp_cpu_id]);
#ifndef MUTANT_NO_REREQUEST
			if
			:: claim[lp_cpu_id] != - 1 -> 
				displaced = claim[lp_cpu_id];
				displaced_queued = claim_queued[lp_cpu_id]
			:: else
			fi
#endif
			claim[lp_cpu_id] = task;
			claim_queued[lp_cpu_id] = (is_clustered(task) && task_queued);
			ipi_pending[lp_cpu_id] = true
		}
	:: else -> 
		printf("claim_victim() no need to preempt: hp_task = %d,lp_ref = %d\n",task,lp_ref);
	fi
}

/* awkernel_async_lib::scheduler::request_preemption()*/ 
// `task_queued` is whether the entry of the task, for which the claim is made, is in its run queue.
inline request_preemption(tid,task,task_queued) {
	short rp_task;bool rp_queued;short rp_displaced;bool rp_displaced_queued;
	d_step {
		rp_task = task;
		rp_queued = task_queued
	}
	
	// A task that loses its claim requests preemption again.
	do
	:: rp_task != - 1 -> 
		claim_victim(tid,rp_task,rp_queued,rp_displaced,rp_displaced_queued);
		d_step {
			rp_task = rp_displaced;
			rp_queued = rp_displaced_queued
		}
	:: else -> break
	od
}

/* awkernel_async_lib::scheduler::clustered::ClusteredScheduler::wake_task()*/ 
inline wake_task(tid,task) {
	lock(tid,lock_global_wake_get_mutex);
	
	// The task always goes to the run queue.
	lock(tid,lock_queue[tasks[task].scheduler_type]);
	d_step{
		printf("wake_task(): push to queue: tid = %d,task = %d\n",tid,task);
		queue[tasks[task].scheduler_type]!!task;
		queued[task] = true
	}
	unlock(tid,lock_queue[tasks[task].scheduler_type]);
	
	request_preemption(tid,task,true);
	
	unlock(tid,lock_global_wake_get_mutex);
	d_step {
		assert(waking[task] > 0);
		waking[task]--
	}
}

// Find the task at the head of the run queue for the CPU: the task of the highest priority that may run on the CPU.
// The run queue is sorted by the task index, so the tasks are examined in the order of the index.
// This must be called in d_step.
inline find_head_for_cpu(sched_type,cpu,ret) {
	byte fh_i;
	ret = - 1;
	for (fh_i : 0 .. TASK_NUM - 1) {
		if
		:: ret == - 1 && queue[sched_type]??[eval(fh_i)] && can_run(fh_i,cpu) -> ret = fh_i
		:: else
		fi
	}
}

// Mark the task, which has just been dequeued, as running on the CPU of tid.
inline start_running(tid,task) {
	d_step {
		printf("start_running(): tid = %d,Chosen task = %d\n",tid,task);
		tasks[task].state = Running;
		queued[task] = false;
		update_runnable_preempted_highest_priority();
		update_running_lowest_priority();
	}
	d_step {
		printf("RUNNING[%d] = %d\n",cpu_id(tid),task);
		RUNNING[cpu_id(tid)] = task;
	}
}

/* awkernel_async_lib::scheduler::clustered::ClusteredScheduler::get_next()*/ 
inline get_next_each_scheduler(tid,ret,sched_type) {
	lock(tid,lock_queue[sched_type]);
	
	short head;
	
	start_get_next:
	skip;
	
	d_step {
		find_head_for_cpu(sched_type,cpu_id(tid),head);
		if
		:: head != - 1 -> 
			queue[sched_type]??eval(head);
			invalidate_claims(head)
		:: else
		fi
	}
	
	if
	:: head != - 1 -> 
		lock(tid,lock_info[head]);
		
		if
		:: tasks[head].state == Terminated -> 
			queued[head] = false;
			unlock(tid,lock_info[head]);
			goto start_get_next
		:: else
		fi
		
		start_running(tid,head);
		
		unlock(tid,lock_info[head]);
		ret = head
	:: else -> 
		ret = - 1
	fi
	
	unlock(tid,lock_queue[sched_type]);
}

/* awkernel_async_lib::scheduler::Scheduler::get_next_if()*/ 
inline get_next_if_each_scheduler(tid,ret,rejected,sched_type,cur) {
	lock(tid,lock_queue[sched_type]);
	
	short head_if;
	
	start_get_next_if:
	skip;
	
	d_step { find_head_for_cpu(sched_type,cpu_id(tid),head_if) }// peek
	
	if
	:: head_if != - 1 -> 
		lock(tid,lock_info[head_if]);
		
		if
		:: tasks[head_if].state == Terminated -> 
			d_step {
				queue[sched_type]??eval(head_if);
				invalidate_claims(head_if);
				queued[head_if] = false
			}
			unlock(tid,lock_info[head_if]);
			goto start_get_next_if
		:: else
		fi
		
		if
		:: head_if < cur -> // The head preempts the running task.
			d_step {
				queue[sched_type]??eval(head_if);
				invalidate_claims(head_if)
			}
			start_running(tid,head_if);
			ret = head_if
		:: else -> // The head stays in the run queue.
			d_step {
				printf("get_next_if(): rejected: tid = %d,head = %d,cur = %d\n",tid,head_if,cur);
				rejected = true
			}
		fi
		
		unlock(tid,lock_info[head_if])
	:: else
	fi
	
	unlock(tid,lock_queue[sched_type]);
}

// For verification. The CPU of tid has just taken `taken`, the claimant of its claim, before the head of the run queues.
// This must not bypass a task of a higher priority that may run on the CPU and holds no claim on another CPU:
// no CPU is going to take that task for it, so it would wait for `taken`, although it could run on this CPU.
// A task of a higher priority that holds a claim on another CPU is taken by that CPU, as in the example of Claimant in Awkernel.
inline assert_no_bypassed_task(tid,taken) {
	d_step {
		byte nb_t;byte nb_c;bool nb_claimed;
		for (nb_t : 0 .. TASK_NUM - 1) {
			nb_claimed = false;
			for (nb_c : 0 .. CPU_NUM - 1) {
				if
				:: nb_c != cpu_id(tid) && claim[nb_c] == nb_t && claim_queued[nb_c] -> nb_claimed = true
				:: else
				fi
			}

			if
			:: nb_t < taken && queued[nb_t] && can_run(nb_t,cpu_id(tid)) && !nb_claimed ->
				printf("assert_no_bypassed_task(): cpu = %d,taken = %d,bypassed = %d\n",cpu_id(tid),taken,nb_t);
				assert(false)
			:: else
			fi
		}
		
		// Reset the variables, so that they do not distinguish the states.
		nb_t = 0;nb_c = 0;nb_claimed = false
	}
}

/* awkernel_async_lib::scheduler::clustered::ClusteredScheduler::get_claimed_if()*/
// Dequeue the claimant, whose entry is in its run queue. The predicate has already accepted it.
inline get_claimed(tid,ret,claimant) {
	lock(tid,lock_queue[tasks[claimant].scheduler_type]);
	
	d_step {
		assert(queue[tasks[claimant].scheduler_type]??[eval(claimant)]);
		assert(can_run(claimant,cpu_id(tid)));
		queue[tasks[claimant].scheduler_type]??eval(claimant);
		invalidate_claims(claimant)
	}
	
	lock(tid,lock_info[claimant]);
	
	if
	:: tasks[claimant].state == Terminated -> 
		queued[claimant] = false
	:: else ->
		start_running(tid,claimant);
		ret = claimant;
		assert_no_bypassed_task(tid,claimant)
	fi

	unlock(tid,lock_info[claimant]);
	unlock(tid,lock_queue[tasks[claimant].scheduler_type]);
}

/* awkernel_async_lib::task::scheduler::get_next_task() */
inline scheduler_get_next(tid,ret) {
	lock(tid,lock_global_wake_get_mutex);
	
	// This CPU chooses its task now, so the preemption requested on it has nothing left to do.
	short gn_claim;bool gn_queued;
	d_step {
		gn_claim = claim[cpu_id(tid)];
		gn_queued = claim_queued[cpu_id(tid)];
		claim[cpu_id(tid)] = - 1;
		claim_queued[cpu_id(tid)] = false
	}
	
#ifndef MUTANT_NO_CLAIMANT
	// The task that claimed this CPU is taken first.
	if
	:: gn_queued -> get_claimed(tid,ret,gn_claim)
	:: else
	fi
#endif
	
	byte sched_i;
	if
	:: ret == - 1 -> 
		for (sched_i : 0 .. SCHEDULER_TYPE_NUM - 1) {
			get_next_each_scheduler(tid,ret,sched_i);
			if
			:: ret != - 1 -> break
			:: else
			fi
		}
	:: else
	fi
	unlock(tid,lock_global_wake_get_mutex);
}

/* awkernel_async_lib::scheduler::get_next_task_if() */
// `cur` is the running task of the CPU of tid.
inline get_next_task_if(tid,ret,cur) {
	short gni_claim;bool gni_queued;short gni_rejected;bool gni_rejected_queued;bool gni_head_rejected;byte gni_s;
	
	lock(tid,lock_global_wake_get_mutex);
	d_step {
		gni_claim = claim[cpu_id(tid)];
		gni_queued = claim_queued[cpu_id(tid)];
		claim[cpu_id(tid)] = - 1;
		claim_queued[cpu_id(tid)] = false;
		handling_ipi[cpu_id(tid)] = false;
		ret = - 1;
		gni_rejected = - 1;
		gni_rejected_queued = false;
		gni_head_rejected = false;
	}
	
#ifndef MUTANT_NO_CLAIMANT
	// The task that claimed this CPU is examined first, if it is a clustered task.
	if
	:: gni_claim != - 1 -> 
		if
		:: is_clustered(gni_claim) && gni_claim < cur -> // The claimant preempts the running task.
			if
			:: gni_queued -> get_claimed(tid,ret,gni_claim)
			:: else// The claimant has left the run queue.
			fi
		:: is_clustered(gni_claim) && gni_claim >= cur -> 
			d_step {
				gni_rejected = gni_claim;
				gni_rejected_queued = gni_queued
			}
		:: else
		fi
	:: else
	fi
#endif
	
	// The head of the run queues is dequeued only if it preempts the running task.
	if
	:: ret == - 1 -> 
		for (gni_s : 0 .. SCHEDULER_TYPE_NUM - 1) {
			get_next_if_each_scheduler(tid,ret,gni_head_rejected,gni_s,cur);
			if
			:: ret != - 1 || gni_head_rejected -> break
			:: else
			fi
		}
	:: else
	fi
	
#ifndef MUTANT_NO_REREQUEST
	// The claimant does not preempt the task that this CPU runs now, and it has lost its claim.
	// Another CPU of its set may run a task of a lower priority.
	if
	:: gni_rejected != - 1 -> request_preemption(tid,gni_rejected,gni_rejected_queued)
	:: else
	fi
#endif
	
	unlock(tid,lock_global_wake_get_mutex);
}
