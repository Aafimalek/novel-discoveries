#!/bin/bash
# queue.sh CASE:TAG ...  -- for each case: wait for its SAT pipeline, stage, build
R=/var/tmp/claude-case3
for ct in "$@"; do
  C=${ct%%:*}; T=${ct##*:}
  until grep -q PIPELINE-DONE $R/sat/$C.noanchor/pipeline.log 2>/dev/null; do sleep 60; done
  if [ ! -f $R/tg/$T/geometry-build-order.txt ]; then
    bash $R/stagecase.sh $C $T > $R/tg/$T.stage.log 2>&1 || { echo "STAGE-FAIL $T"; continue; }
  fi
  bash $R/runcase.sh $T > $R/tg/$T.run.log 2>&1
  echo "$(date -u +%FT%TZ) $(tail -1 $R/tg/$T.run.log)"
done
