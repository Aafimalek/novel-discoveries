#!/bin/bash
# refute.sh TAG PINS [ROUNDS]: generate degone CNF, pure-RUP solve, iterate core extraction
# with length sorting, final LRAT + lrat-check.  Work dir: /var/tmp/claude-degree-one/cases/TAG
set -u
TAG=$1; PINS=$2; ROUNDS=${3:-2}
T=/var/tmp/claude-degree-one; K=/var/tmp/claude-tools/kissat/build/kissat
DT=/var/tmp/claude-tools/drat-trim/drat-trim; LC=/var/tmp/claude-tools/drat-trim/lrat-check
G=$T/repo/degone.py
mkdir -p $T/cases/$TAG && cd $T/cases/$TAG || exit 1
log() { echo "[$(date +%H:%M:%S)] $*" | tee -a refute.log; }
python3 $G $TAG.cnf --pins="$PINS" >> refute.log || exit 1
log "cnf $(sha256sum $TAG.cnf | cut -c1-64) $(head -1 $TAG.cnf)"
cur=$TAG.cnf
sortcore() { python3 - "$1" "$2" <<'PY'
import sys
rows=[l for l in open(sys.argv[1]) if l.strip() and not l.startswith(('c','p'))]
rows.sort(key=lambda l:(len(l.split()), l))
nv=max(abs(int(x)) for l in rows for x in l.split())
open(sys.argv[2],'w').write(f"p cnf {nv} {len(rows)}\n"+''.join(rows))
PY
}
for r in $(seq 1 $ROUNDS); do
  nice -n 10 timeout ${TLIM:-7200} $K --plain -q $cur r$r.drat > r$r.kissat.out 2>&1; rc=$?
  log "round $r kissat rc=$rc drat $(stat -c %s r$r.drat)"
  [ $rc = 20 ] || exit 2
  nice -n 10 $DT $cur r$r.drat -c r$r.core.cnf -t 50000 > r$r.dt.out 2>&1
  grep -q "s VERIFIED" r$r.dt.out || { log "drat-trim failed"; exit 3; }
  log "round $r core $(grep -c ' 0$' r$r.core.cnf) rows; $(grep 'lemmas in core' r$r.dt.out)"
  sortcore r$r.core.cnf r$r.sorted.cnf
  rm -f r$r.drat
  cur=r$r.sorted.cnf
done
cp $cur final.cnf
nice -n 10 timeout ${TLIM:-7200} $K --plain -q final.cnf final.drat > final.kissat.out 2>&1; rc=$?
[ $rc = 20 ] || { log "final kissat rc=$rc"; exit 2; }
nice -n 10 $DT final.cnf final.drat -L final.lrat -t 50000 > final.dt.out 2>&1
grep -q "s VERIFIED" final.dt.out || { log "final drat-trim failed"; exit 3; }
rm -f final.drat
$LC final.cnf final.lrat > final.lc.out 2>&1
log "lrat-check: $(tail -1 final.lc.out)"
python3 - <<'PY' | tee -a refute.log
a=h=r=0
for l in open('final.lrat'):
    f=l.split()
    if f[1]=='d': continue
    z=f.index('0',1); a+=1; h+=len(f)-z-2
print(f"final: additions {a} hints {h}")
PY
log "final.cnf $(sha256sum final.cnf | cut -c1-64) rows $(grep -c ' 0$' final.cnf); final.lrat $(sha256sum final.lrat | cut -c1-64)"
