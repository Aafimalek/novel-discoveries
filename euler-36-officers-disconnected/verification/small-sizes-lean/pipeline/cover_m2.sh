#!/usr/bin/env bash
# The size-16, minimum-two cover: profiles (4) [plain Valid], (3,1) [ValidS], (2,2)
# [whichever proof pick22.sh chained], (2,1,1) split by f(1,0), (1,1,1,1) split by
# f(1,0), f(1,1).  Base formula: --cand --anchor-sym --min-highs (ValidM).
W=/var/tmp/claude-small
until grep -q "^p22:" $W/logs/casechain.log; do sleep 120; done
if grep -q "^p22: cadical c22" $W/logs/casechain.log; then P22=s16m2c22; else P22='s16m2sp22~'; fi
bash $W/cover.sh s16m2cover 16 2 mh "--cand --anchor-sym --min-highs" \
  's16m2p4!' 's16m2sp31~' "$P22" s16m2c211a s16m2c211b \
  s16m2c1111x33 s16m2c1111x23 s16m2c1111x22
