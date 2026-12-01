#!/bin/bash
cd /var/tmp/claude-strengthen
while pgrep -f "[u]seeds.sh" >/dev/null; do sleep 10; done
for s in 0 1 2 3; do CAD_OPTS="--unsat --seed=$s" bash cadrefute.sh zeroX.u1r$s /var/tmp/claude-strengthen/cases/zeroX.u1/final.cnf > /dev/null 2>&1; done
