#!/usr/bin/env bash
# pick the smaller of the p22 proofs (kissat asym sp22 vs cadical min-highs c22) and chain it
W=/var/tmp/claude-small
until grep -q "^s16m2c22 " $W/c16/proofs.log; do sleep 60; done
hc=$(grep "^s16m2c22 exit 0" $W/c16/proofs.log | awk '{print $NF}')
hs=25161004
if [ -n "$hc" ] && [ "$hc" -lt "$hs" ]; then
  echo "p22: cadical c22 $hc < sp22 $hs" >> $W/logs/casechain.log
  bash $W/casechain.sh s16m2c22 16 2 mh
else
  echo "p22: sp22 $hs (c22 ${hc:-failed})" >> $W/logs/casechain.log
  bash $W/casechain.sh s16m2sp22 16 2 asym
fi
