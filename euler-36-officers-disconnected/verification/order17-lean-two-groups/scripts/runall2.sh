#!/bin/bash
# second launch for the six slower formulas: default Kissat first pass, --plain afterwards
cd /var/tmp/claude-case3
( for n in high-double-same.noanchor low-double-same.0.noanchor high-double-cross2.noanchor; do FIRST_PASS_OPTS="" bash /var/tmp/claude-case3/core.sh $n; done ) &
( for n in high-double-cross1.noanchor low-double-cross2.0.noanchor low-double-cross1.0.noanchor; do FIRST_PASS_OPTS="" bash /var/tmp/claude-case3/core.sh $n; done ) &
wait; echo ALL-DONE > /var/tmp/claude-case3/sat/ALL-DONE
