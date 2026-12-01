#!/usr/bin/env bash
# Usage: sweep.sh DELETE OUTDIR  -- every two-insertion slice for one deletion.
# Each UNSAT verdict is checked by drat-trim (DRAT->LRAT) and lrat-check.
set -u
D=$1; OUT=$2; T=${TOOLS:-/var/tmp/claude-tools}
HERE=$(cd "$(dirname "$0")" && pwd); R=$HERE/../replacement32
mkdir -p "$OUT"; J="$OUT/delete$D.jsonl"
for i in $(seq 0 31); do for j in $(seq $((i+1)) 32); do
  key="$D-$i-$j"; grep -q "\"slice\": \"$key\"" "$J" 2>/dev/null && continue
  W=$(mktemp -d)
  python3 "$R/stage.py" "$R/../extension32/points.csv" $D $i $j "$W/i.cnf" > "$W/stage.txt" 2>&1 || { echo "{\"slice\": \"$key\", \"stage\": \"error\"}" >> "$J"; rm -rf "$W"; continue; }
  s0=$(date +%s.%N); timeout ${KTIME:-600} "$T/kissat/build/kissat" --unsat -q "$W/i.cnf" "$W/i.drat" > "$W/k.txt"; k=$?; s1=$(date +%s.%N)
  ver=none; cnf=$(sha256sum "$W/i.cnf" | cut -c1-64); dh=""; lh=""
  if [ $k = 20 ]; then
    "$T/drat-trim/drat-trim" "$W/i.cnf" "$W/i.drat" -L "$W/i.lrat" > "$W/d.txt" 2>&1
    d1=$(tr '\015' '\012' < "$W/d.txt" | grep -a -c "^s VERIFIED")
    "$T/drat-trim/lrat-check" "$W/i.cnf" "$W/i.lrat" > "$W/l.txt" 2>&1; l=$?
    l1=$(grep -a -c "^c VERIFIED" "$W/l.txt")
    [ "$d1" = 1 ] && [ "$l" = 0 ] && [ "$l1" -ge 1 ] && ver=both
    dh=$(sha256sum "$W/i.drat" | cut -c1-64); lh=$(sha256sum "$W/i.lrat" | cut -c1-64)
  fi
  [ $k = 10 ] && cp "$W/k.txt" "$OUT/SAT-$key.txt"
  printf '{"slice": "%s", "kissat_exit": %d, "seconds": %.2f, "cnf": "%s", "drat": "%s", "lrat": "%s", "checked": "%s"}\n' "$key" $k $(echo "$s1 - $s0" | bc) "$cnf" "$dh" "$lh" "$ver" >> "$J"
  rm -rf "$W"
done; done
echo "sweep $D finished"
