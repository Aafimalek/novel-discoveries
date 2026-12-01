#!/bin/bash
# cadrefute.sh TAG IN.cnf : CaDiCaL 2.1.3 --lrat --no-binary -> lrat-trim -> mkcore.py (core renumbered
# to 1..k in input order) -> lrat-check -> hint count.  Dir: /var/tmp/claude-strengthen/cases/TAG
set -u
TAG=$1; IN=$2
T=/var/tmp/claude-strengthen; CAD=/var/tmp/claude-tools/cadical/build/cadical
TRIM=/var/tmp/claude-tools/lrat-trim/lrat-trim; LC=/var/tmp/claude-tools/drat-trim/lrat-check
mkdir -p $T/cases/$TAG && cd $T/cases/$TAG || exit 1
log() { echo "[$(date +%H:%M:%S)] $*" | tee -a refute.log; }
cp $IN in.cnf
log "in $(sha256sum in.cnf | cut -c1-64) $(head -1 in.cnf) opts ${CAD_OPTS:-}"
/usr/bin/time -f "cadical elapsed_s=%e peak_rss_kib=%M" nice -n 10 timeout ${TLIM:-14400} $CAD ${CAD_OPTS:-} -q --lrat --no-binary in.cnf full.lrat > cad.out 2>&1; rc=$?
log "cadical rc=$rc lrat $(stat -c %s full.lrat) $(tail -1 cad.out)"
[ $rc = 20 ] || exit 2
nice -n 10 $TRIM --ascii --rup in.cnf full.lrat trim.lrat > trim.out 2>&1
grep -q "s VERIFIED" trim.out || { log "lrat-trim failed"; exit 3; }
rm -f full.lrat
python3 $T/mkcore.py in.cnf trim.lrat final.cnf final.lrat | tee -a refute.log
rm -f trim.lrat
nice -n 10 $LC final.cnf final.lrat > final.lc.out 2>&1
log "lrat-check: $(grep -c "c VERIFIED" final.lc.out) $(tail -1 final.lc.out)"
python3 - <<"PY" | tee -a refute.log
a=h=neg=0
for l in open("final.lrat"):
    f=l.split()
    if f[1]=="d": continue
    z=f.index("0",1); hs=f[z+1:-1]; a+=1; h+=len(hs); neg+=sum(1 for x in hs if x.startswith("-"))
print(f"final: additions {a} hints {h} negative {neg}")
PY
log "final.cnf $(sha256sum final.cnf | cut -c1-64) rows $(grep -c " 0$" final.cnf); final.lrat $(sha256sum final.lrat | cut -c1-64)"
log DONE
