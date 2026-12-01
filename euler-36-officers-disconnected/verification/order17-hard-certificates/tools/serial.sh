#!/bin/bash
# serial.sh NAME... -- wait until no hard.sh runs, then run hard.sh on the names one at a time.
while pgrep -f "[h]ard.sh " > /dev/null; do sleep 15; done
for n in "$@"; do bash /var/tmp/claude-hard/tools/hard.sh $n; done
echo "SERIAL-DONE $(date -u +%FT%TZ)"
