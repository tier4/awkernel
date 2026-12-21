bool future_blocked[TASK_NUM] = false

// WORKLOAD chooses the scenario (see README.md). The default is 0.
#ifndef WORKLOAD
#define WORKLOAD 0
#endif

// This assumes that there are 4 tasks, with task IDs 0, 1, 2, and 3.
inline future(tid,task,ret) {
	printf("future(): tid = %d, task = %d\n", tid, task);
#if WORKLOAD == 1
	// Task 3 wakes task 0 and terminates. Task 0 wakes tasks 1 and 2 in an arbitrary order, and terminates.
	// Task 3 can terminate while its CPU holds the claim of task 1 or 2, and then the other task wakes.
	if
	:: task == 3 -> wake(tid,0); ret = Ready
	:: task == 0 -> 
		if
		:: wake(tid,2); wake(tid,1);
		:: wake(tid,1); wake(tid,2);
		fi
		ret = Ready
	:: task == 1 || task == 2 -> ret = Ready
	:: else -> assert(false)
	fi
#else
	if
	:: task == 2 -> // 2nd Low priority task
		if
		:: wake(tid,1); wake(tid,0);
		:: wake(tid,0); wake(tid,1);
		fi
		future_blocked[2];
		ret = Ready
	:: task == 3 -> // 1st Low priority task
		wake(tid,2);
		future_blocked[3];
		ret = Ready
	:: task == 0 -> // 1st High priority task
		if
		:: future_blocked[2] = true; future_blocked[3] = true;
		:: future_blocked[3] = true; future_blocked[2] = true;
		fi
		ret = Ready
	:: task == 1 -> // 2nd High priority task
		if
		:: future_blocked[2] = true; future_blocked[3] = true;
		:: future_blocked[3] = true; future_blocked[2] = true;
		fi
		ret = Ready
	:: else -> assert(false);
	fi
#endif
}

#define INIT_TASK 3
