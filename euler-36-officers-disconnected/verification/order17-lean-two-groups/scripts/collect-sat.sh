#!/bin/bash
# collect-sat.sh CASE -- copy SAT pipeline evidence for one corrected formula into the repo
set -eu
C=$1; R=/var/tmp/claude-case3; S=$R/sat/$C.noanchor
V=/mnt/c/Users/aafim/Downloads/Novel-discoveries/nd-worktrees/euler-families/euler-36-officers-disconnected/verification/order17-lean-two-groups
O=$V/certificates/$C; mkdir -p $O
grep -q PIPELINE-DONE $S/pipeline.log
cp $S/pipeline.log $O/pipeline.log
gzip -9 -n -c $S/sorted.cnf > $O/core.sorted.cnf.gz
( cd $S; sha256sum orig.cnf core1.cnf core2.cnf sorted.cnf sorted.lrat; ls -l sorted.lrat | awk '{print "sorted.lrat bytes", $5}' ) > $O/sha256.txt
echo "collected $C"
