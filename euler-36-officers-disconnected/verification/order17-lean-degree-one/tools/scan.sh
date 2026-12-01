#!/bin/bash
# scan.sh LIMIT : solve each sorted partner triple (f1<=f2<=f3) with --plain under LIMIT s
T=/var/tmp/claude-degree-one; mkdir -p $T/scan; cd $T/scan
for f1 in 1 2 3 4 5 6; do for f2 in $(seq $f1 6); do for f3 in $(seq $f2 6); do
  n=t$f1$f2$f3; [ -f $n.out ] && continue
  p="1.0.$f1,2.0.$f2,3.0.$f3"
  [ $f1 -lt 6 ] && p="$p,-1.0.$((f1+1))"; [ $f2 -lt 6 ] && p="$p,-2.0.$((f2+1))"; [ $f3 -lt 6 ] && p="$p,-3.0.$((f3+1))"
  python3 $T/repo/degone.py $n.cnf --pins="$p" > /dev/null
  s=$(date +%s.%N)
  nice -n 10 timeout $1 /var/tmp/claude-tools/kissat/build/kissat --plain -q $n.cnf $n.drat > $n.out 2>&1; rc=$?
  e=$(date +%s.%N)
  echo "$n rc=$rc t=$(echo "$e - $s" | bc) drat=$(stat -c %s $n.drat 2>/dev/null)" | tee -a scan.log
  rm -f $n.drat $n.cnf
done; done; done
