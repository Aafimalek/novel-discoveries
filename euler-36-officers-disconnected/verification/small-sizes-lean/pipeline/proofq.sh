#!/usr/bin/env bash
# proofq.sh JOBFILE : lines "NAME|SIZE|M|SPEC|GENOPTS"; case.py + solve-cnf.sh for each (WSL)
H=/mnt/c/Users/aafim/Downloads/Novel-discoveries/nd-worktrees/euler-small/euler-36-officers-disconnected/verification/small-sizes-lean
W=/var/tmp/claude-small
mkdir -p $W/c16
while IFS='|' read -r n size m spec opts; do
  [ -n "$n" ] || continue
  C=$(python3 $W/spec2ints.py "$spec")
  echo "$C" > $W/c16/$n.cube
  python3 $H/case.py $size $m $W/c16/$n.in.cnf --cube "$C" -- $opts
  start=$(date +%s)
  timeout 10800 bash $H/solve-cnf.sh $n $W/c16/$n.in.cnf ${SOLVER:-kissat} > $W/c16/$n.run.log 2>&1
  echo "$n exit $? $(( $(date +%s)-start ))s $(grep -E '^additions' $W/$n/$n.solve.log 2>/dev/null)" >> $W/c16/proofs.log
  rm -f $W/c16/$n.in.cnf
done < "$1"
