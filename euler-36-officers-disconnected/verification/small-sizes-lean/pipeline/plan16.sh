#!/usr/bin/env bash
# Final size-16 plan (all-coordinate thresholds). Writes two command queues for cmdq.sh.
W=/var/tmp/claude-small
M2A="s16m2t1111z33 s16m2t31 s16m2t4 s16m2t1111x23 s16m2t1111y33 s16m2t1111z22 s16m2t1111z32"
M2B="s16m2t211 s16m2t22 s16m2t1111x33 s16m2t1111y23 s16m2t1111y32 s16m2t1111z23"
M1="s16m1tb s16m1tiA s16m1tiB s16m1tiC1 s16m1tiC2 s16m1tiD1 s16m1tiD2"
{
  for c in $M2A; do echo "bash $W/casechain.sh $c 16 2 mht"; done
  echo "bash $W/cover.sh s16m2tcover 16 2 mht \"--cand --anchor-sym --min-highs --all-thr\" $M2A $M2B"
} > $W/laneA2.q
{
  for c in $M2B; do echo "bash $W/casechain.sh $c 16 2 mht"; done
  for c in $M1; do echo "bash $W/casechain.sh $c 16 1 cst"; done
  echo "bash $W/casechain.sh s16m1tpin 16 1 isopin"
  echo "bash $W/cover.sh s16m1tcover 16 1 cst \"--cand --match --coord-sort --t5 --all-thr\" $M1 s16m1tpin"
  echo "bash $W/final16.sh s16m2tcover s16m1tcover -- $M2A $M2B s16m2tcover $M1 s16m1tpin s16m1tcover"
} > $W/laneB2.q
