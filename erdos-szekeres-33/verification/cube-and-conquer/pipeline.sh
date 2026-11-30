#!/usr/bin/env bash
# Usage: pipeline.sh PARENT.cnf OUTDIR DEPTH [SECONDS]
# Full cube-and-conquer run with one composed proof of the unchanged parent:
#   march_cu -d DEPTH -> complete_tree.py (adds look-ahead-refuted siblings)
#   -> conquer.sh (Kissat --factor=false, DRAT-trim -> LRAT, lrat-check per leaf)
#   -> make_tree.py -> compose_lrat.py -> lrat-check of the composed parent LRAT.
# Refuted siblings that march_cu omitted are solved like other leaves.
# Prints hashes and timings; exits nonzero if any leaf stays open.
set -u
P=$1; O=$2; D=$3; S=${4:-600}
T=${TOOLS:-/var/tmp/claude-tools}; H=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$O"
echo "# pipeline $(date -u +%FT%TZ) depth $D leaf-timeout $S"
sha256sum "$P" "$T/kissat/build/kissat" "$T/cnc/march_cu/march_cu" "$T/drat-trim/drat-trim" "$T/drat-trim/lrat-check"
t0=$(date +%s.%N)
( ulimit -v 2500000; nice -n 10 "$T/cnc/march_cu/march_cu" "$P" -d "$D" -o "$O/cubes.icnf" > "$O/march.log" 2>&1 )
grep -a "refuted leaves\|time" "$O/march.log" | sed 's/^/march: /'
python3 "$H/complete_tree.py" "$O/cubes.icnf" > "$O/leaves.txt"
t1=$(date +%s.%N)
echo "leaves $(wc -l < "$O/leaves.txt") (march cubes $(grep -c '^a ' "$O/cubes.icnf"), added siblings $(grep -c 'missing' "$O/leaves.txt")); cubing seconds $(echo "$t1 - $t0" | bc)"
bash "$H/conquer.sh" "$P" "$O/leaves.txt" "$O/conquer" "$S"
t2=$(date +%s.%N)
python3 - "$O/conquer/results.jsonl" <<'EOF'
import json, sys
rows = [json.loads(l) for l in open(sys.argv[1])]
s = [r["seconds"] for r in rows]
print("leaf solver seconds: total %.1f max %.1f; checked %d of %d; exits %s" % (
    sum(s), max(s), sum(r["checked"] == "both" for r in rows), len(rows),
    sorted({r["kissat_exit"] for r in rows})))
EOF
echo "conquer wall seconds (solve + DRAT-trim + lrat-check) $(echo "$t2 - $t1" | bc)"
python3 "$H/make_tree.py" "$O/leaves.txt" "$O/conquer" > "$O/tree.txt" || { echo "open leaves remain"; exit 1; }
python3 "$H/compose_lrat.py" "$P" "$O/tree.txt" "$O/composed.lrat"
sha256sum "$O/composed.lrat"; ls -l "$O/composed.lrat" | awk '{print "composed bytes", $5}'
( ulimit -v 2500000; nice -n 10 "$T/drat-trim/lrat-check" "$P" "$O/composed.lrat" ) 2>&1 | tr '\015' '\012' | grep -a "VERIFIED\|FAIL\|error" | head -3
t3=$(date +%s.%N)
echo "compose + check seconds $(echo "$t3 - $t2" | bc); total wall $(echo "$t3 - $t0" | bc)"
