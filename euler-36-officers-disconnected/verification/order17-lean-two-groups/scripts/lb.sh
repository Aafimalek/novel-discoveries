#!/bin/bash
# lb.sh DIR MODULE [MEM]  -- build DIR/MODULE.lean with the WSL Lean, one of two slots
set -u
DIR=$1; M=$2; MEM=${3:-2450}
B=/var/tmp/codex-euler-lean-v436; LEAN=$B/verified/lean-4.36.0-linux/bin/lean
R=/var/tmp/claude-case3
export LEAN_PATH="${EXTRA_PATH:-}$DIR:$R/build:$R/objs:$(cat $B/native-lean-path)"
cd $DIR
src=$DIR/$M.lean
[ -s "$src" ] || { echo "EMPTY-OR-MISSING $src"; exit 3; }
# acquire one of two slots
while true; do
  for s in 1 2; do
    exec {fd}>$R/lean.slot$s
    if flock -n $fd; then SLOT=$s; break 2; fi
    exec {fd}>&-
  done
  sleep 5
done
# memory gate
while [ $(awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo) -lt $((MEM+1000)) ]; do sleep 20; done
ssha=$(sha256sum $src | cut -d' ' -f1)
t0=$(date +%s.%N)
/usr/bin/time -f "%e %M" -o $DIR/$M.time timeout 14400 nice -n 5 "$LEAN" -j1 -M$MEM -DwarningAsError=true -R $DIR -o $DIR/$M.olean $src > $DIR/$M.log 2>&1
ec=$?
read el rss < <(tail -1 $DIR/$M.time)
osha=$( [ $ec -eq 0 ] && sha256sum $DIR/$M.olean | cut -d' ' -f1 || echo none)
lsha=$(sha256sum $DIR/$M.log | cut -d' ' -f1)
echo "{\"module\": \"$M\", \"exit\": $ec, \"elapsed_seconds\": $el, \"peak_rss_kib\": $rss, \"mem\": $MEM, \"lean\": \"$("$LEAN" --version)\", \"source_sha256\": \"$ssha\", \"olean_sha256\": \"$osha\", \"log_sha256\": \"$lsha\"}" >> $DIR/receipts.jsonl
echo "$M exit=$ec elapsed=$el rss=$rss"
exit $ec
