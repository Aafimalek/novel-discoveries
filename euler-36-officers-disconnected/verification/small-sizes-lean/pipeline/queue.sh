#!/usr/bin/env bash
# queue.sh JOBFILE : run lines "NAME|BASE|SPEC|TIMEOUT" sequentially
while IFS='|' read -r n b s t; do [ -n "$n" ] && bash /var/tmp/claude-small/exp.sh "$n" "$b" "$s" "$t"; done < "$1"
