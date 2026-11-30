#!/bin/bash
# runcase.sh TAG -- build every unit of one staged case; kernel chain and geometry bands interleave
set -u
T=$1; R=/var/tmp/claude-case3; D=$R/tg/$T; LB=$R/lb.sh
done_ok () { grep -q "\"module\": \"$1\", \"exit\": 0" $D/receipts.jsonl 2>/dev/null && [ -s $D/$1.olean ]; }
build () { done_ok $1 && return 0; bash $LB $D $1; }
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
  build ${T}CoreMatch && build ${T}Linked && echo "CASE-OK $T" || echo "CASE-FAIL $T"
else echo "CASE-FAIL $T"; fi
