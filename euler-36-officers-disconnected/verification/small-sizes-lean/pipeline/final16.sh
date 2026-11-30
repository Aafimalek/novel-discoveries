#!/usr/bin/env bash
# final16.sh M2COVER M1COVER -- CASE... : after both covers are built, compose SmallCard16
# (card_ne_16, seventeen_le) in olean/, then rebuild the size-16 link modules and
# SmallCard16 on the flattened size-17 base (olean17, join17.sh), CASEs in dependency order.
set -uo pipefail
H=/mnt/c/Users/aafim/Downloads/Novel-discoveries/nd-worktrees/euler-small/euler-36-officers-disconnected/verification/small-sizes-lean
W=/var/tmp/claude-small
C2=${1^^}; C1=${2^^}; shift 3
for T in $C1 $C2; do
  until [ -f $W/olean/${T}Linked.olean ]; do sleep 120; done
done
cd $H
LEAN_MEM=11000 bash build-wsl.sh $W/olean SmallCard16 > $W/logs/card16-build.log 2>&1
echo "card16 exit $?" >> $W/logs/final16.log
LEAN_MEM=11000 bash $W/join17.sh SmallMinHighs SmallAllThr SmallIsoPin "$@" SmallCard16 \
  > $W/logs/join17-s16.log 2>&1
echo "join17-s16 exit $?" >> $W/logs/final16.log
