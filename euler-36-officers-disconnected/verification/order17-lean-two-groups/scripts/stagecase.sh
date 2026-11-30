#!/bin/bash
# stagecase.sh CASE TAG   -- stage kernel + geometry units for one corrected formula
set -eu
C=$1; T=$2; R=/var/tmp/claude-case3; S=$R/sat/$C.noanchor; D=$R/tg/$T
V=/mnt/c/Users/aafim/Downloads/Novel-discoveries/nd-worktrees/euler-families/euler-36-officers-disconnected/verification
LEAN=/var/tmp/codex-euler-lean-v436/verified/lean-4.36.0-linux/bin/lean
mkdir -p $R/tg
grep -q PIPELINE-DONE $S/pipeline.log
grep -q "c VERIFIED" $S/pipeline.log
cs=$(sha256sum $S/sorted.cnf | cut -d' ' -f1); ts=$(sha256sum $S/sorted.lrat | cut -d' ' -f1)
add=$(grep -a "LRAT additions" $S/pipeline.log | awk '{print $3}')
if [ "${GEO_ONLY:-0}" = 1 ]; then
  rm -f $D/${T}Geometry*.lean $D/${T}Geometry*.olean
else
rm -rf $D
python3 $V/order17-lean-families/replay-family.py $T --core-sha $cs --trace-sha $ts --additions $add \
  $S/sorted.cnf $S/sorted.lrat $D --lean $LEAN --hints 120000 --cache-size 2048 --stage-only
fi
python3 $V/order17-lean-two-groups/stage-two.py $C $R/cnf/$C.noanchor.cnf $S/sorted.cnf $D --max-rows 512 --max-weight 4000
ls $D | wc -l
