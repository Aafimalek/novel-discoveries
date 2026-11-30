#!/usr/bin/env bash
# cmdq.sh QUEUEFILE : run each line as a bash command, in order; wait for new lines;
# stop at a line "END". Progress in QUEUEFILE.done (one line per finished command).
Q=$1; DONE=$Q.done; touch "$DONE"
n=$(wc -l < "$DONE")
while true; do
  line=$(sed -n "$((n+1))p" "$Q")
  if [ -z "$line" ]; then sleep 30; continue; fi
  [ "$line" = END ] && exit 0
  start=$(date +%s)
  bash -c "$line"; rc=$?
  echo "$(date -u +%FT%TZ) rc=$rc $(( $(date +%s)-start ))s :: $line" >> "$DONE"
  n=$((n+1))
done
