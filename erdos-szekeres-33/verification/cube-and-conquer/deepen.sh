#!/usr/bin/env bash
# Usage: deepen.sh BASE.cnf OUTDIR STEP LEVELS SECONDS [pick]
# Follow one look-ahead path: at each level cube the current formula to depth STEP
# with march_cu, pick cube number `pick` (default 1), append its literals, and
# probe the result with a bounded Kissat run. Diagnostic only; no proofs kept.
set -u
B=$1; O=$2; STEP=$3; L=$4; S=$5; PICK=${6:-1}
T=${TOOLS:-/var/tmp/claude-tools}; H=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$O"; cp "$B" "$O/level0.cnf"
for lv in $(seq 1 "$L"); do
  prev="$O/level$((lv-1)).cnf"
  ( ulimit -v 2500000; timeout 1800 nice -n 10 "$T/cnc/march_cu/march_cu" "$prev" -d "$STEP" -o "$O/level$lv.icnf" > "$O/march$lv.log" 2>&1 )
  n=$(wc -l < "$O/level$lv.icnf"); ref=$(grep -a "refuted leaves" "$O/march$lv.log")
  lits=$(sed -n "${PICK}p" "$O/level$lv.icnf" | sed 's/^a //; s/ 0$//')
  python3 "$H/append_units.py" "$prev" "$O/level$lv.cnf" $lits
  s0=$(date +%s.%N)
  ( ulimit -v 2500000; timeout "$S" nice -n 10 "$T/kissat/build/kissat" -q --unsat "$O/level$lv.cnf" > "$O/k$lv.out" 2>&1 ); k=$?
  s1=$(date +%s.%N)
  printf 'level %d\tcubes %s\t%s\tkissat %d\t%.1f s\n' "$lv" "$n" "$ref" $k $(echo "$s1 - $s0" | bc) | tee -a "$O/deepen.tsv"
  rm -f "$prev"
  [ $k = 20 ] && break
done
