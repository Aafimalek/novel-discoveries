#!/bin/bash
# queue.sh TAG=PINS ... : sequentially refute and build each leaf (leaf.sh), LEANMEM=4000.
T=/var/tmp/claude-degree-one
for arg in "$@"; do tag=${arg%%=*}; pins=${arg#*=}
  echo "[$(date +%H:%M:%S)] start $tag pins=$pins" >> $T/queue.log
  LEANMEM=${LEANMEM:-4000} ROUNDS=${ROUNDS:-2} $T/tools/leaf.sh $tag "$pins" >> $T/queue.log 2>&1
  echo "[$(date +%H:%M:%S)] end $tag rc=$?" >> $T/queue.log
done
