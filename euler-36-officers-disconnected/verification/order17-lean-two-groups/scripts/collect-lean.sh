#!/bin/bash
# collect-lean.sh TAG [SATDIR] -- copy the build evidence of one built case into the repo
# (receipts, build logs, manifest, SHA-256 of every generated source and object, SAT pipeline log + core).
set -eu
T=$1; R=/var/tmp/claude-case3; D=$R/tg/$T
V=/mnt/c/Users/aafim/Downloads/Novel-discoveries/nd-worktrees/euler-families/euler-36-officers-disconnected/verification/order17-lean-two-groups
O=$V/logs/$T; mkdir -p $O
grep -q "CASE-OK $T" $R/tg/$T.run*.log
cp $D/receipts.jsonl $D/manifest.json $D/geometry-build-order.txt $O/
( cd $D; tar czf $O/build-logs.tar.gz --sort=name --mtime=2026-11-30 --owner=0 --group=0 *.log )
( cd $D; sha256sum *.lean *.lrat core.cnf *.olean ) > $O/sources-and-objects.sha256
cp $D/${T}Linked.log $O/
if [ -n "${2:-}" ]; then
  C=$V/certificates/$T; mkdir -p $C
  cp $2/pipeline.log $C/pipeline.log
  gzip -9 -n -c $2/core.cnf > $C/core.cnf.gz
  ( cd $2; sha256sum orig.cnf core.cnf core.lrat; ls -l core.lrat | awk '{print "core.lrat bytes", $5}' ) > $C/sha256.txt
fi
echo "collected $T: $(wc -l < $O/receipts.jsonl) receipts"
