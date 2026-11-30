#!/bin/bash
# run the 9 pipelines two at a time
cd /var/tmp/claude-case3
L1="low-double-same.2.noanchor low-double-cross1.2.noanchor low-double-cross2.2.noanchor high-double-same.noanchor low-double-same.0.noanchor"
L2="high-double-cross1.noanchor high-double-cross2.noanchor low-double-cross2.0.noanchor low-double-cross1.0.noanchor"
( for n in $L1; do bash /var/tmp/claude-case3/core.sh $n; done ) &
( for n in $L2; do bash /var/tmp/claude-case3/core.sh $n; done ) &
wait; echo ALL-DONE > /var/tmp/claude-case3/sat/ALL-DONE
# relaunch used for the six slower formulas (default Kissat first pass):
# FIRST_PASS_OPTS="" bash core.sh NAME   for high-double-{same,cross1,cross2}, low-double-{same,cross1,cross2}.0
