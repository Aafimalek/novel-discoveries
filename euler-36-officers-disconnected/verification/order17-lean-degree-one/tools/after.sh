#!/bin/bash
# after.sh PID CMD... : wait for PID to exit, then run CMD
p=$1; shift; while kill -0 $p 2>/dev/null; do sleep 30; done; exec "$@"
