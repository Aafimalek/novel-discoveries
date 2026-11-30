#!/usr/bin/env bash
# Usage: survey.sh PARENT.cnf OUTDIR DEPTH SECONDS bits [bits ...]
# For each quartet cube (bits = four characters for variables 245 255 420 3585,
# 1 = positive unit), stage parent + units, record march_cu -d DEPTH look-ahead
# statistics, then one bounded Kissat --unsat probe. Diagnostic only.
set -u
P=$1; O=$2; D=$3; S=$4; shift 4
T=${TOOLS:-/var/tmp/claude-tools}; H=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$O"
echo "parent $(sha256sum "$P" | cut -c1-64) depth $D seconds $S" | tee -a "$O/survey.tsv"
for b in "$@"; do
  lits=""; i=0
  for v in 245 255 420 3585; do
    c=${b:$i:1}; i=$((i+1)); [ "$c" = 1 ] && lits="$lits $v" || lits="$lits -$v"
  done
  python3 "$H/append_units.py" "$P" "$O/c$b.cnf" $lits
  h=$(sha256sum "$O/c$b.cnf" | cut -c1-64)
  m0=$(date +%s.%N)
  ( ulimit -v 2500000; timeout 3600 nice -n 10 "$T/cnc/march_cu/march_cu" "$O/c$b.cnf" -d "$D" -o "$O/c$b.icnf" > "$O/march$b.log" 2>&1 )
  m1=$(date +%s.%N)
  ref=$(grep -a "refuted leaves" "$O/march$b.log" | sed 's/^c //')
  fixed=$(grep -a "free variables\|necessary_assignments" "$O/march$b.log" | sed 's/^c //; s/main():: //' | tr '\n' ' ')
  s0=$(date +%s.%N)
  ( ulimit -v 2500000; timeout "$S" nice -n 10 "$T/kissat/build/kissat" -q --unsat "$O/c$b.cnf" > "$O/k$b.out" 2>&1 ); k=$?
  s1=$(date +%s.%N)
  printf 'cube %s\tcnf %s\tmarch %.0f s\t%s\t%s\tkissat %d\t%.1f s\n' "$b" "$h" $(echo "$m1 - $m0" | bc) "$ref" "$fixed" $k $(echo "$s1 - $s0" | bc) | tee -a "$O/survey.tsv"
  rm -f "$O/c$b.cnf"
done
