#!/usr/bin/env bash
# Try kissat --plain variants on a core and report the trimmed LRAT hint counts (run in WSL).
# usage: variants.sh NAME INPUT.cnf OPTS...   (each OPTS item is one quoted option string)
set -uo pipefail
NAME=$1; IN=$2; shift 2
W=/var/tmp/claude-small/$NAME/variants
KISSAT=/var/tmp/claude-tools/kissat/build/kissat
DT=/var/tmp/claude-tools/drat-trim
mkdir -p "$W"; cd "$W"
ulimit -v 2500000
i=0
for opts in "$@"; do
  i=$((i+1)); P=v$i
  start=$(date +%s)
  nice -n 10 timeout 600 "$KISSAT" --plain -q $opts "$IN" --no-binary $P.drat > /dev/null 2>&1; rc=$?
  t=$(( $(date +%s) - start ))
  if [ $rc = 20 ]; then
    nice -n 10 timeout 900 "$DT/drat-trim" "$IN" $P.drat -L $P.lrat > $P.trim.log 2>&1
    h=$(awk '$2!="d"{z=0;for(i=2;i<=NF;i++)if($i=="0"){z=i;break}; h+=NF-1-z; a++} END{print a, h}' $P.lrat)
  else h="-"; fi
  echo "$P [$opts] rc=$rc ${t}s additions/hints: $h"
  rm -f $P.drat
done
