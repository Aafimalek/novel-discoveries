#!/usr/bin/env bash
# Usage: knuth.sh BASE.cnf OUTDIR STEP LEVELS SECONDS SEED
# Knuth-style random path through a look-ahead cube tree. At each level the
# current formula is cubed to depth STEP with march_cu; one open cube is chosen
# uniformly at random (python random.Random(SEED)), its literals are appended,
# and the result is probed by a bounded Kissat run. The product of open-cube
# counts along the path estimates the number of open leaves at that depth.
# Diagnostic only: no proofs are kept and no closure is claimed.
set -u
B=$1; O=$2; STEP=$3; L=$4; S=$5; SEED=$6
T=${TOOLS:-/var/tmp/claude-tools}; H=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$O"; cp "$B" "$O/level0.cnf"; prod=1
printf 'base %s sha256 %s step %s seconds %s seed %s\n' "$B" "$(sha256sum "$B" | cut -c1-64)" "$STEP" "$S" "$SEED" | tee -a "$O/knuth.tsv"
for lv in $(seq 1 "$L"); do
  prev="$O/level$((lv-1)).cnf"
  ( ulimit -v 2500000; timeout 3600 nice -n 10 "$T/cnc/march_cu/march_cu" "$prev" -d "$STEP" -o "$O/level$lv.icnf" > "$O/march$lv.log" 2>&1 ); m=$?
  n=$(grep -c '^a ' "$O/level$lv.icnf" 2>/dev/null || echo 0)
  ref=$(grep -a "refuted leaves" "$O/march$lv.log" | sed 's/^c //')
  if [ "$n" = 0 ]; then
    printf 'level %d\tmarch_exit %d\topen 0\t%s\tpath closed by look-ahead\n' "$lv" $m "$ref" | tee -a "$O/knuth.tsv"; break
  fi
  prod=$(echo "$prod * $n" | bc)
  pick=$(python3 -c "import random; r=random.Random('$SEED-$lv'); print(r.randrange($n)+1)")
  lits=$(grep '^a ' "$O/level$lv.icnf" | sed -n "${pick}p" | sed 's/^a //; s/ 0$//')
  python3 "$H/append_units.py" "$prev" "$O/level$lv.cnf" $lits
  s0=$(date +%s.%N)
  ( ulimit -v 2500000; timeout "$S" nice -n 10 "$T/kissat/build/kissat" -q --unsat "$O/level$lv.cnf" > "$O/k$lv.out" 2>&1 ); k=$?
  s1=$(date +%s.%N)
  printf 'level %d\topen %s\tpick %s\t%s\tprod %s\tkissat %d\t%.1f s\n' "$lv" "$n" "$pick" "$ref" "$prod" $k $(echo "$s1 - $s0" | bc) | tee -a "$O/knuth.tsv"
  rm -f "$prev"
  [ $k = 20 ] && break
  [ $k = 10 ] && { echo "SAT on sampled path at level $lv (not a geometric claim)" | tee -a "$O/knuth.tsv"; break; }
done
