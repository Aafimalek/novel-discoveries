#!/usr/bin/env bash
# Re-solve the length-sorted core of a case to shrink its RUP certificate (run in WSL).
#
# usage: shrink-case.sh NAME ROUND
# Reads /var/tmp/claude-small/NAME/NAME.core.cnf (ROUND 1) or NAME.r{ROUND-1}.core.cnf,
# writes NAME.r{ROUND}.{sorted.cnf,core.cnf,core.lrat,shrink.log}.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
NAME=$1; R=$2
W=/var/tmp/claude-small/$NAME
KISSAT=/var/tmp/claude-tools/kissat/build/kissat
DT=/var/tmp/claude-tools/drat-trim
cd "$W"
if [ "$R" = 1 ]; then IN=$NAME.core.cnf; else IN=$NAME.r$((R-1)).core.cnf; fi
P=$NAME.r$R
exec > >(tee "$P.shrink.log") 2>&1
echo "shrink $NAME round $R input $IN $(sha256sum "$IN" | cut -d' ' -f1)"
# stable sort of the clauses by length (literal order inside clauses is kept)
python3 - "$IN" "$P.sorted.cnf" <<'PY'
import sys
rows=[l.split() for l in open(sys.argv[1],'rb') if l.strip() and not l.startswith((b'c',b'p'))]
rows.sort(key=len)
nv=max(abs(int(x)) for r in rows for x in r[:-1])
with open(sys.argv[2],'wb') as f:
    f.write(b'p cnf %d %d\n'%(nv,len(rows)))
    for r in rows: f.write(b' '.join(r)+b'\n')
PY
ulimit -v 2500000
set +e
start=$(date +%s)
nice -n 10 "$KISSAT" --plain -q "$P.sorted.cnf" --no-binary "$P.drat"
rc=$?
set -e
echo "kissat exit $rc ($(( $(date +%s) - start )) s)"
[ "$rc" = 20 ] || exit 1
nice -n 10 "$DT/drat-trim" "$P.sorted.cnf" "$P.drat" -L "$P.raw.lrat" | grep -E "^s |core|RAT"
python3 "$HERE/renumber.py" "$P.sorted.cnf" "$P.raw.lrat" "$P.core.cnf" "$P.core.lrat"
"$DT/lrat-check" "$P.core.cnf" "$P.core.lrat" > "$P.lratcheck.log" 2>&1 || true
cat "$P.lratcheck.log"
grep -qx "c VERIFIED" "$P.lratcheck.log"
echo "lrat-check core: VERIFIED"
awk '$2!="d"{z=0;for(i=2;i<=NF;i++)if($i=="0"){z=i;break}; h+=NF-1-z; a++} END{print "additions",a,"hints",h}' "$P.core.lrat"
sha256sum "$P.core.cnf" "$P.core.lrat"
rm -f "$P.drat" "$P.raw.lrat"
