#!/bin/bash
# runx.sh CASE TAG SATCASE ORIG.cnf : stage and build the kernel chain of one strengthened formula.
#   CASE    stage-x.py case name (zero, one, high-double-same, ...)
#   TAG     Lean tag (XZero, XOne, XHiSame, ...)
#   SATCASE directory under /var/tmp/claude-strengthen/cases holding final.cnf / final.lrat / in.cnf
#   ORIG    hash-pinned corrected formula (input of strengthen.py)
#   XCNF    strengthened formula ORIG ++ extraDegreeRows (default: SATCASE/in.cnf)
set -u
C=$1; T=$2; SC=$3; ORIG=$4; XCNF=${5:-}
R=/var/tmp/claude-strengthen; D=$R/x/$T; S=$R/cases/$SC; LB=$R/lb.sh
V=/mnt/c/Users/aafim/Downloads/Novel-discoveries/nd-worktrees/euler-strengthen/euler-36-officers-disconnected/verification
LEAN=/var/tmp/codex-euler-lean-v436/verified/lean-4.36.0-linux/bin/lean
log() { echo "[$(date +%F' '%T)] $*"; }
if [ ! -s $D/geometry-build-order.txt ]; then
  grep -q "c VERIFIED" $S/final.lc.out || { log "no verified certificate in $S"; exit 1; }
  cs=$(sha256sum $S/final.cnf | cut -d' ' -f1); ts=$(sha256sum $S/final.lrat | cut -d' ' -f1)
  add=$(grep -h "final: additions" $S/refute.log | awk '{print $3}')
  rm -rf $D; mkdir -p $R/x
  python3 $V/order17-lean-families/replay-family.py $T --core-sha $cs --trace-sha $ts --additions $add \
    $S/final.cnf $S/final.lrat $D --lean $LEAN --hints 120000 --cache-size 2048 --stage-only || exit 1
  python3 $V/order17-lean-strengthen/stage-x.py $C $ORIG ${XCNF:-$S/in.cnf} $S/final.cnf $D || exit 1
  sed -i "s#include_str \"core.cnf\"#include_str \"$D/core.cnf\"#" $D/*.lean
  grep -c "include_str \"/" $D/*.lean | grep -v ":0" | wc -l
  log "staged $T: $(ls $D/*.lean | wc -l) modules"
fi
done_ok () {
  [ -s $D/$1.olean ] || return 1
  local h=$(sha256sum $D/$1.lean | cut -d' ' -f1)
  grep "\"module\": \"$1\"," $D/receipts.jsonl 2>/dev/null | tail -1 | grep -q "\"exit\": 0,.*\"source_sha256\": \"$h\""
}
build () { done_ok $1 && return 0; bash $LB $D $1 ${MEM:-4000}; }
kernel () {
  for m in $(python3 -c "import json;print(' '.join(u['module'] for u in json.load(open('$D/manifest.json'))['units'] if u['kind']!='driver'))"); do
    build $m || { echo "KERNEL-FAIL $m"; return 1; }
  done; echo KERNEL-OK
}
geometry () {
  for m in $(cat $D/geometry-build-order.txt); do build $m || { echo "GEOM-FAIL $m"; return 1; }; done; echo GEOM-OK
}
kernel > $D/kernel.out 2>&1 &
KP=$!
geometry > $D/geometry.out 2>&1
GS=$?
wait $KP; KS=$?
if [ $GS -eq 0 ] && [ $KS -eq 0 ]; then
  build ${T}CoreMatch && build ${T}Linked && log "CASE-OK $T" || log "CASE-FAIL $T"
else log "CASE-FAIL $T (geometry $GS kernel $KS)"; fi
