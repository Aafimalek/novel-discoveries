#!/bin/bash
# hardjoin.sh [MODULE:MEM:GATE ...] -- build the hard-refutation modules on the MinTwoAfterQ2
# environment, in order (lean -M MEM; wait for GATE MiB available).  Default:
# HardRefutations:4000:4500 MinTwoHardConditional:11000:7500.
# Closure resolution as in ../order17-lean-two-groups/scripts/join.sh (import-path.py): the
# case-3 join objects (TwoGroupsConditional, TwoGroupsJoinConditional) come from
# /var/tmp/claude-case3/join, the rest of the MinTwoAfterQ2 environment as there.
set -u
H=/var/tmp/claude-hard; O=$H/build; R=/var/tmp/claude-case3; C=/var/tmp/claude-c17
B=/var/tmp/codex-euler-lean-v436; LEAN=$B/verified/lean-4.36.0-linux/bin/lean
V=/mnt/c/Users/aafim/Downloads/Novel-discoveries/nd-worktrees/euler-families/euler-36-officers-disconnected/verification
SPECS=${*:-HardRefutations:4000:4500 MinTwoHardConditional:11000:7500}
mkdir -p $O; cd $O
exec >> $O/hardjoin.log 2>&1
echo "== $(date -u +%FT%TZ) $SPECS"; "$LEAN" --version
for s in $SPECS; do m=${s%%:*}; cp $V/order17-hard-certificates/$m.lean $O/; [ -s $O/$m.lean ] || { echo "EMPTY-SOURCE $m"; exit 3; }; done
build () {
  local m=$1 mem=$2 gate=$3
  python3 -I $R/import-path.py $O/$m.lean $O $R/join $R/tg $R/build $R/objs $C/q2 $C/structure \
    $C/compose $C/geometry-serial-link $B/c17-negative $C \
    --src $V/order17-lean-families $V/order17-lean-two-groups > $O/closure-$m.txt \
    || { echo "CLOSURE-FAIL $m"; grep "^MISSING" $O/closure-$m.txt; exit 1; }
  grep "^NOTE\|^modules" $O/closure-$m.txt
  export LEAN_PATH="$(tail -1 $O/closure-$m.txt):$O:$(cat $B/native-lean-path)"
  while [ $(awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo) -lt $gate ]; do sleep 30; done
  sha256sum $O/$m.lean
  /usr/bin/time -f "$m elapsed_s=%e peak_rss_kib=%M" timeout 14400 nice -n 10 "$LEAN" -j1 -M$mem \
    -DwarningAsError=true -R $O -o $O/$m.olean $O/$m.lean; local ec=$?
  echo "$m exit=$ec"; [ $ec -eq 0 ] || exit $ec
  sha256sum $O/$m.lean $O/$m.olean
}
for s in $SPECS; do IFS=: read m mem gate <<< "$s"; build $m $mem $gate; done
echo HARDJOIN-OK
