#!/usr/bin/env bash
# cover.sh NAME SIZE M MODE GENOPTS LEMMA... : wait until every lemma case has a Linked
# object, then build the cover formula (base + negated cubes), solve it (CaDiCaL LRAT),
# and stage/build it with casechain.sh (empty cube: the module also proves no_design).
# LEMMA is CASE[!|~] ; its cube is read from c16/CASE.cube.
set -uo pipefail
NAME=$1; SIZE=$2; M=$3; MODE=$4; GENOPTS=$5; shift 5
H=/mnt/c/Users/aafim/Downloads/Novel-discoveries/nd-worktrees/euler-small/euler-36-officers-disconnected/verification/small-sizes-lean
W=/var/tmp/claude-small
specs=(); lem=()
for l in "$@"; do
  c=${l%!}; c=${c%[~]}
  T=${c^^}
  until [ -f $W/olean/${T}Linked.olean ]; do sleep 120; done
  specs+=("$l:$(cat $W/c16/$c.cube)")
  lem+=(--lemma "$l:$(cat $W/c16/$c.cube)")
done
cd $W/c16
: > $NAME.cube
python3 $H/case.py $SIZE $M $NAME.in.cnf "${lem[@]}" -- $GENOPTS > $W/logs/$NAME-case.log 2>&1 || exit 1
bash $H/solve-cnf.sh $NAME $W/c16/$NAME.in.cnf cadical-lrat > $W/c16/$NAME.run.log 2>&1 || exit 1
echo "$NAME exit 0 $(grep -E '^additions' $W/$NAME/$NAME.solve.log)" >> $W/c16/proofs.log
bash $W/casechain.sh $NAME $SIZE $M $MODE "${specs[@]}"
