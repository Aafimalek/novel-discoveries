#!/bin/bash
# run_solver.sh CNF PROOF TIMEOUT_S  -- Kissat under the shared-machine limits
ulimit -v 2500000
exec nice -n 10 timeout "$3" /var/tmp/claude-tools/kissat/build/kissat --no-binary "$1" "$2"
