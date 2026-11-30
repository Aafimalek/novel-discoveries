#!/bin/bash
# join.sh -- build TwoGroupsClosed and TwoGroupsJoin on the MinTwoAfterQ2 environment.
# The import closure is resolved by import-path.py: the case-3 objects first, then the
# environment of MinTwoAfterQ2 (q2 objects, structure, compose, serial C17 route as used by
# AllUsedComplete, see ../order17-lean-allused-unified/README.md).  Copies of a module in
# several directories must be byte-identical (NOTE lines are reported in closure.txt).
set -u
R=/var/tmp/claude-case3; J=$R/join; C=/var/tmp/claude-c17; B=/var/tmp/codex-euler-lean-v436
V=/mnt/c/Users/aafim/Downloads/Novel-discoveries/nd-worktrees/euler-families/euler-36-officers-disconnected/verification
LEAN=$B/verified/lean-4.36.0-linux/bin/lean
mkdir -p $J; cd $J
exec > $J/join.log 2>&1
"$LEAN" --version
for m in TwoGroupsClosed TwoGroupsJoin; do cp $V/order17-lean-two-groups/$m.lean $J/; done
sha256sum TwoGroupsClosed.lean TwoGroupsJoin.lean
[ -s TwoGroupsClosed.lean ] && [ -s TwoGroupsJoin.lean ] || { echo EMPTY-SOURCE; exit 3; }
closure () {
  python3 $R/import-path.py $J/$1.lean $J $R/tg $R/build $R/objs $C/q2 $C/structure $C/compose \
    $C/geometry-serial-link $B/c17-negative $C --src $V/order17-lean-families > $J/closure-$1.txt
}
build () {
  closure $1 || { echo "CLOSURE-FAIL $1"; grep "^MISSING" $J/closure-$1.txt; exit 1; }
  grep "^NOTE" $J/closure-$1.txt
  export LEAN_PATH="$(tail -1 $J/closure-$1.txt):$J:$(cat $B/native-lean-path)"
  while [ $(awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo) -lt $(($2 + 500)) ]; do sleep 30; done
  /usr/bin/time -f "$1 elapsed_s=%e peak_rss_kib=%M" timeout 14400 nice -n 10 "$LEAN" -j1 -M$2 \
    -DwarningAsError=true -R $J -o $J/$1.olean $J/$1.lean; ec=$?
  echo "$1 exit=$ec"; [ $ec -eq 0 ] || exit $ec
  sha256sum $J/$1.lean $J/$1.olean
}
build TwoGroupsClosed 6000
build TwoGroupsJoin 11000
echo JOIN-OK
