#!/bin/bash
# leaf.sh TAG PINS : refute (if needed), stage geometry + kernel replay, build all leaf modules.
set -u
TAG=$1; PINS=$2
T=/var/tmp/claude-degree-one; C=$T/cases/$TAG; B=$C/build
LEAN=/var/tmp/codex-euler-lean-v436/verified/lean-4.36.0-linux/bin/lean
[ -f $C/final.lrat ] || $T/tools/${REFUTER:-cadrefute}.sh $TAG "$PINS" || exit 1
grep -q "c VERIFIED" $C/final.lc.out || { echo "lrat-check failed"; exit 1; }
cd $C
if [ ! -d $B ]; then
  rm -rf stage kernel
  python3 $T/repo/stage-degone.py $TAG "$PINS" $TAG.cnf final.cnf stage --max-rows ${MAXROWS:-300} --max-weight ${MAXW:-2500} > stage.log 2>&1 || { cat stage.log; exit 1; }
  adds=$(python3 -c "
n=0
for l in open('final.lrat'):
    f=l.split()
    if f[1]!='d': n+=1
print(n)")
  python3 $T/repo/replay-family.py $TAG --core-sha $(sha256sum final.cnf | cut -c1-64) \
    --trace-sha $(sha256sum final.lrat | cut -c1-64) --additions $adds final.cnf final.lrat kernel \
    --lean $LEAN --hints ${HINTS:-120000} --cache-size 2048 --stage-only > kernel.log 2>&1 || { cat kernel.log; exit 1; }
  mkdir -p $B
  cp stage/*.lean kernel/*.lean kernel/*.lrat kernel/core.cnf $B/
  rm -f $B/FastRupDriver.lean
  python3 - <<PY > $B/build-order.txt
import json
m=json.load(open('kernel/manifest.json'))
for u in m['units']:
    if u['module']!='FastRupDriver': print(u['module'])
for l in open('stage/geometry-build-order.txt'): print(l.strip())
print('${TAG}CoreMatch'); print('${TAG}Linked')
PY
fi
if [ "${RESTAGE:-0}" = 1 ]; then
  rm -rf stage; rm -f $B/${TAG}Geometry* $B/${TAG}CoreMatch.* $B/${TAG}Linked.*
  python3 $T/repo/stage-degone.py $TAG "$PINS" $TAG.cnf final.cnf stage --max-rows ${MAXROWS:-300} --max-weight ${MAXW:-2500} > stage.log 2>&1 || { cat stage.log; exit 1; }
  cp stage/*.lean $B/
  python3 - <<PY > $B/build-order.txt
import json
m=json.load(open('kernel/manifest.json'))
for u in m['units']:
    if u['module']!='FastRupDriver': print(u['module'])
for l in open('stage/geometry-build-order.txt'): print(l.strip())
print('${TAG}CoreMatch'); print('${TAG}Linked')
PY
fi
cd $B
EXTRA_LEAN_PATH=$T/lean python3 $T/tools/leanbuild.py $B receipts.jsonl $(cat build-order.txt) > build.log 2>&1
rc=$?; tail -3 build.log | cut -c1-300; echo "leaf $TAG build rc=$rc"
exit $rc
