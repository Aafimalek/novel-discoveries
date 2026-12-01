#!/bin/bash
cd /var/tmp/claude-strengthen
for s in 1 2 3 4 5 6; do CAD_OPTS="--unsat --seed=$s" bash cadrefute.sh zeroX.u$s /var/tmp/claude-strengthen/zeroX.cnf > /dev/null 2>&1; done
for s in 1 2 3 4; do CAD_OPTS="--unsat --seed=$s" bash cadrefute.sh oneX.u$s /var/tmp/claude-strengthen/oneX.cnf > /dev/null 2>&1; done
