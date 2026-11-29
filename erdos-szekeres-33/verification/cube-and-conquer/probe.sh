#!/usr/bin/env bash
# Usage: probe.sh BASE.cnf CUBES.icnf OUTDIR SECONDS idx [idx ...]
# Bounded Kissat probe of selected cubes (1-based line numbers of the icnf).
# Records exit code and time only; no proof is kept, so results are diagnostic.
set -u
B=$1; C=$2; O=$3; S=$4; shift 4
T=${TOOLS:-/var/tmp/claude-tools}; H=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$O"
for i in "$@"; do
  lits=$(sed -n "${i}p" "$C" | sed 's/^a //; s/ 0$//')
  python3 "$H/append_units.py" "$B" "$O/p$i.cnf" $lits
  s0=$(date +%s.%N)
  ( ulimit -v 2500000; timeout "$S" nice -n 10 "$T/kissat/build/kissat" -q --unsat "$O/p$i.cnf" > "$O/p$i.out" 2>&1 ); k=$?
  s1=$(date +%s.%N)
  printf '%s\t%d\t%.1f\n' "$i" $k $(echo "$s1 - $s0" | bc) | tee -a "$O/probe.tsv"
  rm -f "$O/p$i.cnf"
done
