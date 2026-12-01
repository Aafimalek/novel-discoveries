#!/bin/bash
# join.sh MODULE:MEM:GATE ... -- build closing modules in /var/tmp/claude-strengthen/join, in order.
# The import closure is resolved by ../../order17-lean-two-groups/scripts/import-path.py over:
# this build (join, lean, x/<TAG>, objs), the degree-one join environment (join, lean, DOne build),
# the c17 composition directories of MinTwoAfterQ2 (as in the degree-one join), and the small-size
# objects (olean17, olean).  Copies of a module in several directories must be byte-identical
# (NOTE lines in closure-*.txt).  Lean -M MEM, wait for GATE MiB available.
set -u
S=/var/tmp/claude-strengthen; J=$S/join; C=/var/tmp/claude-c17; B=/var/tmp/codex-euler-lean-v436
O=/var/tmp/claude-degree-one; SM=/var/tmp/claude-small
SMSRC=/mnt/c/Users/aafim/Downloads/Novel-discoveries/nd-worktrees/euler-small/euler-36-officers-disconnected/verification/small-sizes-lean
V=/mnt/c/Users/aafim/Downloads/Novel-discoveries/nd-worktrees/euler-strengthen/euler-36-officers-disconnected/verification
LEAN=$B/verified/lean-4.36.0-linux/bin/lean
mkdir -p $J; cd $J
exec >> $J/join.log 2>&1
echo "== $(date -u +%FT%TZ) $*"; "$LEAN" --version
for s in "$@"; do m=${s%%:*}; cp $V/order17-lean-strengthen/$m.lean $J/; [ -s $J/$m.lean ] || { echo "EMPTY-SOURCE $m"; exit 3; }; done
build () {
  local m=$1 mem=$2 gate=$3
  python3 $V/order17-lean-two-groups/scripts/import-path.py $J/$m.lean $J $S/lean $S/x $S/objs \
    $O/join $O/lean $O/cases/DOne/build \
    $C/structure $C/q2 $C/compose $C/unified2/cases/pilot $C/unified/c01 $C/unified2/fixtures/Pilot \
    $C/unified2/fixtures $C/unified/c01/fixtures $C/unified/base $C/unified2/cases $C/geometry-serial-link \
    $B/c17-negative $C/geometry $C/geometry16 $C/c16-kernel $C/geometry15 $C/c15-kernel $C/c14 \
    $SM/olean17 $SM/olean \
    --src $V/order17-lean-families $V/order17-lean-strengthen $V/order17-lean-two-groups $O/lean \
    $SMSRC $SM/stage/* > $J/closure-$m.txt \
    || { echo "CLOSURE-FAIL $m"; grep "^MISSING\|^UNRES\|^RESOLVE" $J/closure-$m.txt; exit 1; }
  grep "^NOTE\|^NO-SOURCE\|^modules" $J/closure-$m.txt
  export LEAN_PATH="$(tail -1 $J/closure-$m.txt):$J:$(cat $B/native-lean-path)"
  while [ $(awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo) -lt $gate ]; do sleep 30; done
  sha256sum $J/$m.lean
  /usr/bin/time -f "$m elapsed_s=%e peak_rss_kib=%M" timeout 21600 nice -n 10 "$LEAN" -j1 -M$mem \
    -DwarningAsError=true -R $J -o $J/$m.olean $J/$m.lean; local ec=$?
  echo "$m exit=$ec"; [ $ec -eq 0 ] || exit $ec
  sha256sum $J/$m.lean $J/$m.olean
}
for s in "$@"; do IFS=: read m mem gate <<< "$s"; build $m $mem $gate; done
echo JOIN-OK
