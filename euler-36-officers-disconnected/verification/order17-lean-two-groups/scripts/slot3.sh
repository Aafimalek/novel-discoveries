#!/bin/bash
# slot3.sh NAME:TAG[:INPUT] ... -- one serial slot: CaDiCaL LRAT, stage, kernel + geometry build, per formula
R=/var/tmp/claude-case3
until grep -q LOWRUN-DONE $R/lowrun.log 2>/dev/null; do sleep 30; done
for x in "$@"; do
  IFS=: read C T IN <<< "$x"
  if ! grep -q PIPELINE-DONE $R/cad/$C.noanchor/pipeline.log 2>/dev/null; then
    bash $R/cad.sh $C.noanchor $IN
  fi
  grep -q "c VERIFIED" $R/cad/$C.noanchor/pipeline.log || { echo "$(date -u +%FT%TZ) SAT-FAIL $C"; continue; }
  echo "$(date -u +%FT%TZ) LRAT-OK $C $(grep -a 'LRAT additions' $R/cad/$C.noanchor/pipeline.log)"
  if [ ! -f $R/tg/$T/geometry-build-order.txt ]; then
    SRC=cad bash $R/stagecase.sh $C $T > $R/tg/$T.stage.log 2>&1 || { echo "STAGE-FAIL $T"; continue; }
  fi
  MEM=4000 bash $R/runcase.sh $T > $R/tg/$T.run.log 2>&1
  echo "$(date -u +%FT%TZ) $(tail -1 $R/tg/$T.run.log)"
done
echo SLOT3-DONE
