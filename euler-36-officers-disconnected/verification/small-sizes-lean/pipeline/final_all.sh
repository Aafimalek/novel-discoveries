#!/usr/bin/env bash
# Compose size 16 (SmallCard16) and rebuild all size-16 links on the size-17 base.
W=/var/tmp/claude-small
if grep -q "^p22: cadical c22" $W/logs/casechain.log; then P22=s16m2c22; else P22=s16m2sp22; fi
bash $W/final16.sh s16m2p4 s16m2sp31 $P22 s16m2c211a s16m2c211b s16m2c1111x33 \
  s16m2c1111x23 s16m2c1111x22 s16m2cover s16m1b s16m1iA s16m1iB s16m1iC1 s16m1iC2 \
  s16m1iC3 s16m1cover
