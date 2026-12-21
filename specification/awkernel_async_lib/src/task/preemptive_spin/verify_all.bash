#!/bin/bash

# Verify every property for every configuration of the model.
#
# usage: [MEMLIM=<MB>] [WORKLOADS="<WORKLOAD>..."] bash verify_all.bash
#
# A case of WORKLOAD=0 requires up to 42 GB of memory, and a case of WORKLOAD=1 up to 4 GB.
# If MEMLIM is set, `pan` stops when it has used that amount of memory, and the case is reported as failed.
#
# WORKLOADS chooses the scenarios to verify (see README.md). The default is "0 1".

# Stop if the model does not compile.
set -euo pipefail

# "<WORKLOAD> <AFFINITY_PATTERN> <SCHED_TYPE_PATTERN>"
CONFIGS=()
for workload in ${WORKLOADS:-0 1}; do
    for affinity_pattern in 0 1 2 3; do
        for sched_type_pattern in 0 1 2 3; do
            CONFIGS+=("$workload $affinity_pattern $sched_type_pattern")
        done
    done
done

# Without clustered tasks, each safety property is verified in its own run.
LTLS_WITHOUT_AFFINITY=(ensure_priority eventually_prerequisites eventually_terminate runnable_is_queued claim_implies_ipi)

# With clustered tasks, `safety` is the conjunction of all the safety properties.
LTLS_WITH_AFFINITY=(safety eventually_prerequisites eventually_terminate)

CFLAGS=(-w -O3 -DCOLLAPSE -DVECTORSZ=5000 -DNFAIR=3)
if [ -n "${MEMLIM:-}" ]; then
    CFLAGS+=("-DMEMLIM=$MEMLIM")
fi

failed=0

for config in "${CONFIGS[@]}"; do
    read -r workload affinity_pattern sched_type_pattern <<< "$config"

    if [ "$affinity_pattern" -eq 0 ]; then
        ltls=("${LTLS_WITHOUT_AFFINITY[@]}")
    else
        ltls=("${LTLS_WITH_AFFINITY[@]}")
    fi

    # One verifier holds every property, and `-N` selects one of them.
    rm -f pan.* *.trail pan *.tmp
    spin -DWORKLOAD="$workload" -DAFFINITY_PATTERN="$affinity_pattern" -DSCHED_TYPE_PATTERN="$sched_type_pattern" -a preemptive.pml
    gcc "${CFLAGS[@]}" -o pan pan.c

    for ltl in "${ltls[@]}"; do
        echo "==============================================================="
        echo "Verifying with LTL=$ltl, WORKLOAD=$workload, AFFINITY_PATTERN=$affinity_pattern and SCHED_TYPE_PATTERN=$sched_type_pattern"
        echo "==============================================================="

        log=$(mktemp)

        # `pan` reports a violation by `errors: N`, not by its exit status.
        # A search that stops at the memory limit also prints `errors: 0`, so it is checked too.
        if ! ./pan -a -n -m30000 -N "$ltl" 2>&1 | tee "$log"; then
            echo "FAILED: pan exited abnormally (LTL=$ltl, WORKLOAD=$workload, AFFINITY_PATTERN=$affinity_pattern, SCHED_TYPE_PATTERN=$sched_type_pattern)"
            failed=1
        elif ! grep -q "errors: 0" "$log" || grep -q -e "reached -DMEMLIM bound" -e "out of memory" -e "max search depth too small" "$log"; then
            echo "FAILED: LTL=$ltl, WORKLOAD=$workload, AFFINITY_PATTERN=$affinity_pattern, SCHED_TYPE_PATTERN=$sched_type_pattern"
            failed=1
        fi

        rm -f "$log"

        echo ""
    done
done

if [ "$failed" -ne 0 ]; then
    echo "Some properties were violated, or the verification did not complete."
    exit 1
fi

echo "All properties hold."
