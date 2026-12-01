#!/usr/bin/env bash
# Usage: conquer.sh PARENT.cnf LEAVES.txt OUTDIR [SECONDS]
# For each leaf "<lits> 0 ..." of LEAVES.txt: write PARENT + unit rows, run
# Kissat (--unsat, bounded), and on exit 20 check the DRAT with drat-trim (-L
# LRAT output) and the LRAT with the separate lrat-check. Results go to
# OUTDIR/results.jsonl (resumable). LRATs of checked leaves are kept gzipped in
# OUTDIR/lrat/ for compose_lrat.py; leaf CNFs and DRATs are deleted.
set -u
P=$1; L=$2; O=$3; S=${4:-600}
T=${TOOLS:-/var/tmp/claude-tools}; H=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$O/lrat"; J="$O/results.jsonl"; touch "$J"
n=0
while IFS= read -r line <&3; do
  n=$((n+1)); lits=$(echo "$line" | sed 's/ 0.*$//')
  grep -q "\"leaf\": $n," "$J" && continue
  W=$(mktemp -d)
  python3 "$H/append_units.py" "$P" "$W/c.cnf" $lits
  s0=$(date +%s.%N)
  ( ulimit -v 2500000; timeout "$S" nice -n 10 "$T/kissat/build/kissat" -q --unsat --factor=false "$W/c.cnf" "$W/c.drat" > "$W/k.txt" 2>&1 ); k=$?
  s1=$(date +%s.%N)
  ver=none; dh=""; lh=""
  if [ $k = 20 ]; then
    ( ulimit -v 2500000; nice -n 10 "$T/drat-trim/drat-trim" "$W/c.cnf" "$W/c.drat" -L "$W/c.lrat" > "$W/d.txt" 2>&1 )
    d1=$(tr '\015' '\012' < "$W/d.txt" | grep -a -c "^s VERIFIED")
    ( ulimit -v 2500000; nice -n 10 "$T/drat-trim/lrat-check" "$W/c.cnf" "$W/c.lrat" > "$W/l.txt" 2>&1 ); l=$?
    l1=$(tr '\015' '\012' < "$W/l.txt" | grep -a -c "^c VERIFIED")
    dh=$(sha256sum "$W/c.drat" | cut -c1-64); lh=$(sha256sum "$W/c.lrat" | cut -c1-64)
    if [ "$d1" = 1 ] && [ "$l" = 0 ] && [ "$l1" -ge 1 ]; then
      ver=both; gzip -c "$W/c.lrat" > "$O/lrat/leaf$n.lrat.gz"
    fi
  fi
  [ $k = 10 ] && cp "$W/k.txt" "$O/SAT-leaf$n.txt"
  cnf=$(sha256sum "$W/c.cnf" | cut -c1-64)
  printf '{"leaf": %d, "cube": "%s", "kissat_exit": %d, "seconds": %.2f, "cnf": "%s", "drat": "%s", "lrat": "%s", "checked": "%s"}\n' \
    $n "$lits" $k $(echo "$s1 - $s0" | bc) "$cnf" "$dh" "$lh" "$ver" >> "$J"
  rm -rf "$W"
done 3< "$L"
echo "conquer finished: $(grep -c '"checked": "both"' "$J") checked of $n leaves"
