#!/usr/bin/env bash
# usage: launch.sh LOG CMD...  -- detached run in WSL
LOG=$1; shift
setsid nohup "$@" > "$LOG" 2>&1 < /dev/null &
sleep 2
echo "launched pid $! -> $LOG"
