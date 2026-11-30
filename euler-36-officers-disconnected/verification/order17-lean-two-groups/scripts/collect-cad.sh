#!/bin/bash
# collect-cad.sh NAME -- copy the CaDiCaL-route SAT evidence of one formula into certificates/NAME
# (pipeline log, gzipped core, SHA-256 of input/core/LRAT; the LRAT itself stays in /var/tmp).
set -eu
N=$1; S=/var/tmp/claude-case3/cad/$N.noanchor
O=/mnt/c/Users/aafim/Downloads/Novel-discoveries/nd-worktrees/euler-families/euler-36-officers-disconnected/verification/order17-lean-two-groups/certificates/$N
grep -q PIPELINE-DONE $S/pipeline.log; grep -q "c VERIFIED" $S/pipeline.log
mkdir -p $O; grep -av "^c " $S/pipeline.log | grep -av "^$" > $O/pipeline.log; grep -aE "^c (NOT )?VERIFIED" $S/pipeline.log >> $O/pipeline.log
gzip -9 -n -c $S/core.cnf > $O/core.cnf.gz
( cd $S; sha256sum orig.cnf core.cnf core.lrat; ls -l core.lrat | awk '{print "core.lrat bytes", $5}' ) > $O/sha256.txt
echo "collected $N"
