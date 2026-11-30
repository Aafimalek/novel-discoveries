#!/usr/bin/env bash
# casechain.sh NAME SIZE M MODE [LEMMA...] : shrink round 1 (if smaller), stage, build chain.
# MODE: asym | csort | plain. Cube from /var/tmp/claude-small/c16/NAME.cube (may be empty).
set -uo pipefail
NAME=$1; SIZE=$2; M=$3; MODE=$4; shift 4
H=/mnt/c/Users/aafim/Downloads/Novel-discoveries/nd-worktrees/euler-small/euler-36-officers-disconnected/verification/small-sizes-lean
W=/var/tmp/claude-small
TAG=${NAME^^}
cd $W/$NAME || exit 1
if [ ! -f $NAME.r1.core.lrat ] && ! grep -q "^cadical" $NAME.solve.log; then bash $H/shrink-case.sh $NAME 1 > $W/logs/$NAME-shrink.log 2>&1; fi
h0=$(awk '$2!="d"{z=0;for(i=2;i<=NF;i++)if($i=="0"){z=i;break}; h+=NF-1-z} END{print h+0}' $NAME.core.lrat)
h1=$(awk '$2!="d"{z=0;for(i=2;i<=NF;i++)if($i=="0"){z=i;break}; h+=NF-1-z} END{print h+0}' $NAME.r1.core.lrat 2>/dev/null || echo 999999999999)
if [ -f $NAME.r1.core.lrat ] && [ "$h1" -lt "$h0" ]; then P=$NAME.r1; else P=$NAME; fi
echo "$NAME using $P (hints $h0 vs r1 $h1)" >> $W/logs/casechain.log
opts=""; [ "$MODE" = isopin ] && opts="--isopin"; [ "$MODE" = mht ] && opts="--mht"; [ "$MODE" = cst ] && opts="--cst"; [ "$MODE" = mh ] && opts="--mh"; [ "$MODE" = asym ] && opts="--asym"; [ "$MODE" = csort ] && opts="--csort"
lem=(); for l in "$@"; do lem+=(--lemma "$l"); done
CUBE=$(cat $W/c16/$NAME.cube 2>/dev/null || true)
rm -rf $W/stage/$NAME
python3 $H/stage.py $NAME $SIZE $M $W/$NAME/$P.core.cnf $W/$NAME/$P.core.lrat $W/stage/$NAME $opts --cube "$CUBE" "${lem[@]}" >> $W/logs/casechain.log 2>&1 || exit 1
LEAN_MEM=${LEAN_MEM:-6000} BUILD_SCRIPT=build-wsl.sh bash $H/build-case.sh $W/olean $W/stage/$NAME ${TAG}ProofCore > $W/logs/$NAME-kernel-build.log 2>&1
