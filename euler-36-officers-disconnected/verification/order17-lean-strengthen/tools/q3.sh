#!/bin/bash
cd /var/tmp/claude-strengthen
for n in "$@"; do bash cadrefute.sh $n.X /var/tmp/claude-strengthen/$n.X.cnf > $n.nohup 2>&1; done
