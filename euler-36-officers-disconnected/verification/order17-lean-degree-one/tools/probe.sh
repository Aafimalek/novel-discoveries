#!/bin/bash
# probe.sh LIMIT NAME=PINS ... : solve each sequentially with kissat --plain under LIMIT s; log to probe.log
T=/var/tmp/claude-degree-one; mkdir -p $T/probe; cd $T/probe
L=$1; shift
for arg in "$@"; do n=${arg%%=*}; p=${arg#*=}
  grep -q "^$n " probe.log 2>/dev/null && continue
  python3 $T/repo/degone.py $n.cnf --pins="$p" > /dev/null
  s=$(date +%s.%N)
  nice -n 10 timeout $L /var/tmp/claude-tools/kissat/build/kissat --plain -q $n.cnf $n.drat > $n.out 2>&1; rc=$?
  e=$(date +%s.%N)
  echo "$n rc=$rc t=$(echo "$e - $s" | bc) drat=$(stat -c %s $n.drat) pins=$p" >> probe.log
  rm -f $n.drat $n.cnf
done
