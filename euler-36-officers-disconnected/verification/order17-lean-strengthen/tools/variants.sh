#!/bin/bash
cd /var/tmp/claude-strengthen
while pgrep -f "[s]eeds.sh" >/dev/null; do sleep 10; done
bash q3.sh low-double-same.2 low-double-cross1.2 low-double-cross2.2
for o in unsat plain; do CAD_OPTS="--$o" bash cadrefute.sh zeroX.$o /var/tmp/claude-strengthen/zeroX.cnf > /dev/null 2>&1; done
CAD_OPTS="--unsat" bash cadrefute.sh oneX.unsat /var/tmp/claude-strengthen/oneX.cnf > /dev/null 2>&1
