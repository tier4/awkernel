#define TASK_NUM 4
#define WORKER_NUM TASK_NUM// Prepare same number of worker threads as tasks.
#define IR_HANDLER_NUM TASK_NUM// Prepare same number of interrupt handlers as tasks.
#define CPU_NUM 2
#define SCHEDULER_TYPE_NUM 2

#include "data_structure.pml"
#include "for_verification.pml"
#include "future_mock.pml"
#include "utility.pml"

// AFFINITY_PATTERN chooses the CPU affinity of the clustered tasks. 0 means that there is no clustered task.
#ifndef AFFINITY_PATTERN
#define AFFINITY_PATTERN 0
#endif

#if AFFINITY_PATTERN > 0
#include "clustered.pml"
#else

inline set_need_preemption(tid,task) {
	lock(tid,lock_info[task]);
	tasks[task].need_preemption = true;
	unlock(tid,lock_info[task])
}

/* awkernel_async_lib::scheduler::request_preemption()*/ 
inline request_preemption(tid,task) {
	short lp_ref;short lp_running;short lp_cpu_id;bool already_running;
	atomic{
		printf("request_preemption(): task = %d\n",task);
		lp_ref = - 1;lp_running = - 1;lp_cpu_id = - 1;already_running = false;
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
	
	// Find the CPU whose task has the lowest priority.
	// A CPU with a claim counts as running the task of the claimed priority.
	// This holds even if the CPU runs no task, as in claim_victim of clustered.pml.
	// An idle CPU without a claim is skipped.
	short reference_task;
	for (c_i : 0 .. CPU_NUM - 1) {
		if
#ifdef MUTANT_IDLE_CLAIM_IGNORED
		:: tasks_running[c_i] == - 1 -> skip
#else
		:: tasks_running[c_i] == - 1 && claim[c_i] == - 1 -> skip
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
				lp_running = tasks_running[c_i];
				lp_cpu_id = c_i;
			:: else
			fi
		fi
	}
	
	if
	:: !already_running && task < lp_ref -> // If lp_ref is - 1,preemption will not be requested.
		// The victim can run no task if it holds a claim.
		if
		:: lp_running != - 1 -> set_need_preemption(tid,lp_running)
		:: else
		fi
		d_step{
			printf("request_preemption() send IPI: hp_task = %d,lp_running = %d,lp_cpu_id = %d,interrupt_enabled[lp_cpu_id] = %d\n",task,lp_running,lp_cpu_id,interrupt_enabled[lp_cpu_id]);
			claim[lp_cpu_id] = task;
			ipi_pending[lp_cpu_id] = true
		}
	:: else -> 
		printf("request_preemption() no need to preempt: hp_task = %d,lp_ref = %d\n",task,lp_ref);
	fi
}

/* awkernel_async_lib::scheduler::fifo::PrioritizedFIFOScheduler::wake_task()*/ 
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
	
	request_preemption(tid,task);
	
	unlock(tid,lock_global_wake_get_mutex);
	d_step {
		assert(waking[task] > 0);
		waking[task]--
	}
}

#endif// AFFINITY_PATTERN > 0

/* awkernel_async_lib::task::ArcWake::wake()*/ 
inline wake(tid,task) {
	waking[task]++;
	lock(tid,lock_info[task]);
	
	if
	:: tasks[task].state == Running || tasks[task].state == Runnable || tasks[task].state == Preempted -> 
		d_step{
			printf("wake() set need_sched: tid = %d,task = %d,state = %e\n",tid,task,tasks[task].state);
			tasks[task].need_sched = true;
			assert(waking[task] > 0);
			waking[task]--;
		}
		unlock(tid,lock_info[task])
	:: tasks[task].state == Terminated -> 
		d_step{
			printf("wake() already terminated: tid = %d,task = %d,state = %e\n",tid,task,tasks[task].state);
			assert(waking[task] > 0);
			waking[task]--;
		}
		unlock(tid,lock_info[task])
	:: tasks[task].state == Waiting || tasks[task].state == Initialized -> 
		d_step{
			printf("wake() call wake_task(): tid = %d,task = %d,state = %e\n",tid,task,tasks[task].state);
			tasks[task].state = Runnable;
			update_runnable_preempted_highest_priority();
		}
		unlock(tid,lock_info[task]);
		wake_task(tid,task)
	:: else -> assert(false)
	fi
}

#if AFFINITY_PATTERN == 0

/* awkernel_async_lib::scheduler::fifo::PrioritizedFIFOScheduler::get_next()*/ 
inline get_next_each_scheduler(tid,ret,sched_type) {
	lock(tid,lock_queue[sched_type]);
	
	byte head;
	
	start_get_next:
	
	if
	:: d_step { queue[sched_type]?[head] -> queue[sched_type]?head };
		lock(tid,lock_info[head]);
		
		if
		:: tasks[head].state == Terminated -> 
			queued[head] = false;
			unlock(tid,lock_info[head]);
			goto start_get_next
		:: tasks[head].state == Preempted -> 
			tasks[head].need_preemption = false
		:: else
		fi
		
		d_step {
			printf("scheduler_get_next(): tid = %d,Chosen task = %d\n",tid,head);
			tasks[head].state = Running;
			queued[head] = false;
			update_runnable_preempted_highest_priority();
			update_running_lowest_priority();
		}
		d_step {
			printf("RUNNING[%d] = %d\n",cpu_id(tid),head);
			RUNNING[cpu_id(tid)] = head;
		}
		
		unlock(tid,lock_info[head]);
		ret = head
	:: else -> 
		ret = - 1
	fi

	unlock(tid,lock_queue[sched_type]);
}

/* awkernel_async_lib::scheduler::Scheduler::get_next_if() and take_head_if()*/ 
inline get_next_if_each_scheduler(tid,ret,rejected,sched_type,cur) {
	lock(tid,lock_queue[sched_type]);
	
	byte head_if;
	
	start_get_next_if:
	
	if
	:: d_step { queue[sched_type]?[head_if] -> queue[sched_type]?<head_if> };// peek
		lock(tid,lock_info[head_if]);
		
		if
		:: tasks[head_if].state == Terminated -> 
			d_step {
				queue[sched_type]?head_if;
				queued[head_if] = false
			}
			unlock(tid,lock_info[head_if]);
			goto start_get_next_if
		:: else
		fi
		
		if
		:: head_if < cur -> // The head preempts the running task.
			queue[sched_type]?head_if;
			
			if
			:: tasks[head_if].state == Preempted -> 
				tasks[head_if].need_preemption = false
			:: else
			fi
			
			d_step {
				printf("get_next_if(): tid = %d,Chosen task = %d\n",tid,head_if);
				tasks[head_if].state = Running;
				queued[head_if] = false;
				update_runnable_preempted_highest_priority();
				update_running_lowest_priority();
			}
			d_step {
				printf("RUNNING[%d] = %d\n",cpu_id(tid),head_if);
				RUNNING[cpu_id(tid)] = head_if;
			}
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

/* awkernel_async_lib::task::scheduler::get_next_task() */
inline scheduler_get_next(tid,ret) {
	lock(tid,lock_global_wake_get_mutex);
	
	// This CPU takes the best task of the run queues now, so the preemption requested on it has nothing left to do.
	claim[cpu_id(tid)] = - 1;
	
	byte sched_i;
	for (sched_i : 0 .. SCHEDULER_TYPE_NUM - 1) {
		get_next_each_scheduler(tid,ret,sched_i);
		if
		:: ret != - 1 -> break
		:: else
		fi
	}
	unlock(tid,lock_global_wake_get_mutex);
}

#endif// AFFINITY_PATTERN == 0

/* awkernel_async_lib::task::preempt::get_next_task()*/ 
inline preempt_get_next(tid,ret) {
	d_step { 
		if
		:: NEXT_TASK[cpu_id(tid)] != - 1 -> 
			ret = NEXT_TASK[cpu_id(tid)];
			NEXT_TASK[cpu_id(tid)] = - 1
		:: else
		fi
	}
}

/* awkernel_async_lib::task::get_next_task()*/ 
inline get_next_task(tid,ret) {
	preempt_get_next(tid,ret);
	
	if
	:: ret == - 1 -> scheduler_get_next(tid,ret)
	:: else -> 
		d_step {
			printf("RUNNING[%d] = %d\n",cpu_id(tid),ret);
			RUNNING[cpu_id(tid)] = ret
		}
	fi
}

inline context_switch(cur_tid,next_tid) {
	d_step {
		assert(!workers[next_tid].pooled);
		assert(workers[next_tid].executing_in == - 1);
		printf("context_switch(): cur_tid = %d,next_tid = %d\n",cur_tid,next_tid);
		workers[next_tid].executing_in = cpu_id(cur_tid);
		workers[cur_tid].executing_in = - 1
	}
}

inline set_preempt_context(task,tid) {
	d_step {
		tasks[task].thread = tid;
		workers[tid].used_as_preempt_ctx = true
	}
}

inline re_schedule(tid) {
	byte preempted;
	
	if
	:: d_step{ PREEMPTED_TASK[cpu_id(tid)]?[preempted] -> PREEMPTED_TASK[cpu_id(tid)]?preempted; }
		wake_task(tid,preempted)
	:: else
	fi
}

inline yield_preempted_and_wake_task(cur_task,cur_tid,next_tid) {
	lock(cur_tid,lock_info[cur_task]);
	set_preempt_context(cur_task,cur_tid);
	d_step {
		tasks[cur_task].state = Preempted;
		waking[cur_task]++;// The preempted task is re-queued by re_schedule().
		update_runnable_preempted_highest_priority();
		update_running_lowest_priority();
	}
	unlock(cur_tid,lock_info[cur_task]);
	
	PREEMPTED_TASK[cpu_id(cur_tid)]!cur_task;
	
	d_step {
		handling_interrupt[cur_tid] = false;
		context_switch(cur_tid,next_tid);
	}
	
	re_schedule(cur_tid)
}

inline take_pooled_thread(ret) {
	d_step {
		ret = - 1;
		
		byte w_i;
		for (w_i : 0 .. WORKER_NUM - 1) {
			if
			:: workers[w_i].pooled -> 
				ret = w_i;
				workers[w_i].pooled = false;
				break
			:: else
			fi
		}
		
		assert(ret != - 1)
		printf("take_pooled_thread(): ret_tid = %d\n",ret);
	}
}

inline take_preempt_context(task,ret) {
	d_step {
		ret = tasks[task].thread;
		tasks[task].thread = - 1;
		assert(workers[ret].executing_in == - 1);
		assert(workers[ret].used_as_preempt_ctx);
		workers[ret].used_as_preempt_ctx = false
	}
}

/* 
* kernel::x86_64::interrupt_handler::preemption() ~ awkernel_async_lib::task::do_preemption()
* In this model,Worker and InterruptHandler has one-to-one relationship, so tid equals the interrupt handler's id.
*/ 
proctype interrupt_handler(byte tid) provided (workers[tid].executing_in != - 1) {
	byte cpu_id_;short cur_task;short hp_task;short next_thread;bool rejected;byte sched_i_h;
	
	do
	:: d_step {(interrupt_enabled[cpu_id(tid)] && ipi_pending[cpu_id(tid)]) -> 
			cpu_id_ = cpu_id(tid);
			ipi_pending[cpu_id_] = false;
			handling_ipi[cpu_id_] = true;
			interrupt_enabled[cpu_id_] = false;
			workers[tid].interrupted = true;
			handling_interrupt[tid] = true;
			printf("Received IPI request. cpu_id = %d\n",cpu_id_);
		}
		
		cur_task = RUNNING[cpu_id_];
		
		// The IPI is dropped if there is no running task: run_main takes the next task by itself.
		if
		:: d_step{cur_task == - 1 -> 
			printf("There is no running task in cpu_id %d\n",cpu_id_);
			handling_ipi[cpu_id_] = false;}
			goto finish
		:: else
		fi
		
#if AFFINITY_PATTERN > 0
		get_next_task_if(tid,hp_task,cur_task);
#else
		/* awkernel_async_lib::scheduler::get_next_task_if() */
		// The head of the run queues is dequeued only if it preempts the running task.
		lock(tid,lock_global_wake_get_mutex);
		d_step {
			claim[cpu_id_] = - 1;
			handling_ipi[cpu_id_] = false;
			hp_task = - 1;
			rejected = false;
		}
		for (sched_i_h : 0 .. SCHEDULER_TYPE_NUM - 1) {
			get_next_if_each_scheduler(tid,hp_task,rejected,sched_i_h,cur_task);
			if
			:: hp_task != - 1 || rejected -> break
			:: else
			fi
		}
		unlock(tid,lock_global_wake_get_mutex);
#endif
		
		if
		:: hp_task == - 1 -> goto finish
		:: else
		fi
		
		printf("Preemption Occurs: cpu_id = %d,cur_task = %d,hp_task = %d\n",cpu_id_,cur_task,hp_task);
		lock(tid,lock_info[hp_task]);
		if
		:: d_step { tasks[hp_task].thread != - 1 -> take_preempt_context(hp_task,next_thread); }
			unlock(tid,lock_info[hp_task]);
			yield_preempted_and_wake_task(cur_task,tid,next_thread)
		:: else -> // Otherwise,get a thread from the thread pool or create a new thread.
			unlock(tid,lock_info[hp_task]);
			take_pooled_thread(next_thread);
			d_step {
				assert(NEXT_TASK[cpu_id_] == - 1);
				NEXT_TASK[cpu_id_] = hp_task;
			}
			yield_preempted_and_wake_task(cur_task,tid,next_thread)
		fi
		
		finish:
		atomic {
			interrupt_enabled[cpu_id(tid)] = true;// iretq
			workers[tid].interrupted = false
			handling_interrupt[tid] = false;
		}
	od
}

inline yield_and_pool(cur_task,cur_tid,next_tid) {
	d_step {
		printf("yield_and_pool(): cur_task = %d,cur_tid = %d,next_tid = %d\n",cur_task,cur_tid,next_tid);
		assert(workers[cur_tid].executing_in != - 1);
		assert(!workers[cur_tid].used_as_preempt_ctx);
		workers[cur_tid].pooled = true;
		context_switch(cur_tid,next_tid);
	}
	
	re_schedule(cur_tid)
}

proctype run_main(byte tid) provided (workers[tid].executing_in != - 1 && !workers[tid].interrupted && !wait_for_weak_fairness[tid]) {
	printf("proc %d (run_main),tid = %d\n",_pid,tid);
	if
	:: tid >= CPU_NUM -> re_schedule(tid);// thread_entry();
	:: else
	fi
	
	mtype poll_result;byte next_ctx;
	
	start:
	atomic {
		consecutive_run_main_loop[tid]++;
		if
		:: consecutive_run_main_loop[tid] == MAX_CONSECUTIVE_RUN_MAIN_LOOP -> 
			printf("consecutive_run_main_loop[%d] == MAX_CONSECUTIVE_RUN_MAIN_LOOP\n",tid);
			resume_requests!tid;
			wait_for_weak_fairness[tid] = true;
		:: else
		fi
	}
	
	if
	:: num_terminated == TASK_NUM -> goto end
	:: else
	fi
	
	short task = - 1;
	get_next_task(tid,task);
	
	if
	:: task == - 1 -> 
		// sleep_cpu() enables interrupts. An IPI delivered here is dropped because there is no running task.
		d_step {
			if
			:: ipi_pending[cpu_id(tid)] -> ipi_pending[cpu_id(tid)] = false
			:: else
			fi
		}
		goto start
	:: d_step{else -> consecutive_run_main_loop[tid] = 0;}
	fi
	
	// If the next task is a preempted task, then the current task will yield to the thread holding the next task.
	// After that, the current thread will be stored in the thread pool.
	lock(tid,lock_info[task]);
	if
	:: d_step{tasks[task].thread != - 1 -> 
		take_preempt_context(task,next_ctx);}
		unlock(tid,lock_info[task]);
		yield_and_pool(task,tid,next_ctx);
		goto start
	:: else -> unlock(tid,lock_info[task])
	fi
	
	// Invoke a task.
	interrupt_enabled[cpu_id(tid)] = true;
	future(tid,task,poll_result);
	interrupt_enabled[cpu_id(tid)] = false;
	
	d_step {
		assert(RUNNING[cpu_id(tid)] == task);
		printf("RUNNING[%d] = - 1\n",cpu_id(tid));
		RUNNING[cpu_id(tid)] = - 1;
	}
	
	lock(tid,lock_info[task]);
	if
	:: d_step{poll_result == Pending -> 
		printf("result_future Pending: tid = %d,task = %d\n",tid,task);}
		d_step {
			tasks[task].state = Waiting;
			update_running_lowest_priority();
		}
		
		if
		:: tasks[task].need_sched -> 
			tasks[task].need_sched = false;
			unlock(tid,lock_info[task]);
			wake(tid,task);
			goto start
		:: else
		fi
	:: d_step{poll_result == Ready -> 
		printf("result_future Ready: tid = %d,task = %d\n",tid,task);}
		if
		:: tasks[task].state != Terminated -> 
			num_terminated++
		:: else -> assert(false)
		fi
		
		d_step {
			tasks[task].state = Terminated;
			update_running_lowest_priority();
			printf("Terminated: tid = %d,task = %d,state = %e,num_terminated = %d,\n",tid,task,tasks[task].state,num_terminated);
		}
	fi
	
	unlock(tid,lock_info[task]);
	
	goto start;
	
	end:
	skip;
	// The worker sleeps forever. As above, an IPI delivered here is dropped.
	d_step {
		if
		:: ipi_pending[cpu_id(tid)] -> ipi_pending[cpu_id(tid)] = false
		:: else
		fi
	}
}


init {
	byte i;
	
	for (i: 0 .. TASK_NUM - 1) {
		tasks[i].id = i;
	}
	tasks[0].scheduler_type = 0;
#if SCHED_TYPE_PATTERN==0
	tasks[1].scheduler_type = 0;tasks[2].scheduler_type = 0;tasks[3].scheduler_type = 0;
#elif SCHED_TYPE_PATTERN==1
	tasks[1].scheduler_type = 0;tasks[2].scheduler_type = 0;tasks[3].scheduler_type = 1;
#elif SCHED_TYPE_PATTERN==2
	tasks[1].scheduler_type = 0;tasks[2].scheduler_type = 1;tasks[3].scheduler_type = 1;
#elif SCHED_TYPE_PATTERN==3
	tasks[1].scheduler_type = 1;tasks[2].scheduler_type = 1;tasks[3].scheduler_type = 1;
#endif
	
	wake(0,INIT_TASK);
	
	for (i: 0 .. IR_HANDLER_NUM - 1) {
		run interrupt_handler(i);
	}
	
	for (i: 0 .. WORKER_NUM - 1) {
		run run_main(i);
	}
	
	atomic {
		for (i: 0 .. CPU_NUM - 1) {
			workers[i].pooled = false;
			workers[i].executing_in = i;
		}
	}
}

#include "ltl.pml"
