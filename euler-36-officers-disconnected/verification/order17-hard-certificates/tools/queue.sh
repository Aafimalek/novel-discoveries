#!/bin/bash
# queue.sh NAME... -- run hard.sh on the names, two at a time.
printf '%s\n' "$@" | xargs -P 2 -I{} bash /var/tmp/claude-hard/tools/hard.sh {}
echo "QUEUE-DONE $(date -u +%FT%TZ)"
