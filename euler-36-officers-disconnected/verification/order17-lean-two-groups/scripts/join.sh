#!/bin/bash
# join.sh [MODULE:MEM:GATE ...] -- build join modules on the MinTwoAfterQ2 environment, in order.
# Default: TwoGroupsClosed:6000:4000 TwoGroupsJoin:11000:7500 (lean -M MEM; wait for GATE MiB free).
# The import closure is resolved by import-path.py: the case-3 objects first, then the
# environment of MinTwoAfterQ2 (q2 objects, structure, compose, serial C17 route as used by
# AllUsedComplete, see ../order17-lean-allused-unified/README.md).  Copies of a module in
# several directories must be byte-identical (NOTE lines are reported in closure-*.txt).
set -u
R=/var/tmp/claude-case3; J=$R/join; C=/var/tmp/claude-c17; B=/var/tmp/codex-euler-lean-v436
V=/mnt/c/Users/aafim/Downloads/Novel-discoveries/nd-worktrees/euler-families/euler-36-officers-disconnected/verification
LEAN=$B/verified/lean-4.36.0-linux/bin/lean
SPECS=${*:-TwoGroupsClosed:6000:4000 TwoGroupsJoin:11000:7500}
mkdir -p $J; cd $J
exec >> $J/join.log 2>&1
echo "== $(date -u +%FT%TZ) $SPECS"; "$LEAN" --version
for s in $SPECS; do m=${s%%:*}; cp $V/order17-lean-two-groups/$m.lean $J/; [ -s $J/$m.lean ] || { echo "EMPTY-SOURCE $m"; exit 3; }; done
build () {
  local m=$1 mem=$2 gate=$3
  python3 $R/import-path.py $J/$m.lean $J $R/tg $R/build $R/objs $C/q2 $C/structure $C/compose \
    $C/geometry-serial-link $B/c17-negative $C --src $V/order17-lean-families > $J/closure-$m.txt \
    || { echo "CLOSURE-FAIL $m"; grep "^MISSING" $J/closure-$m.txt; exit 1; }
  grep "^NOTE\|^modules" $J/closure-$m.txt
  export LEAN_PATH="$(tail -1 $J/closure-$m.txt):$J:$(cat $B/native-lean-path)"
  while [ $(awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo) -lt $gate ]; do sleep 30; done
  sha256sum $J/$m.lean
  /usr/bin/time -f "$m elapsed_s=%e peak_rss_kib=%M" timeout 14400 nice -n 10 "$LEAN" -j1 -M$mem \
    -DwarningAsError=true -R $J -o $J/$m.olean $J/$m.lean; local ec=$?
  echo "$m exit=$ec"; [ $ec -eq 0 ] || exit $ec
  sha256sum $J/$m.lean $J/$m.olean
}
for s in $SPECS; do IFS=: read m mem gate <<< "$s"; build $m $mem $gate; done
echo JOIN-OK
