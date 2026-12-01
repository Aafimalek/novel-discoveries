#!/bin/bash
# collect.sh TAG SATCASE : copy evidence of one kernel chain into the repo (logs/x/TAG)
set -u
T=$1; SC=$2; R=/var/tmp/claude-strengthen; D=$R/x/$T
O=/mnt/c/Users/aafim/Downloads/Novel-discoveries/nd-worktrees/euler-strengthen/euler-36-officers-disconnected/verification/order17-lean-strengthen/logs/x/$T
mkdir -p $O
cp $D/receipts.jsonl $D/manifest.json $D/geometry-build-order.txt $O/
for f in $D/*.log; do cp $f $O/; done
(cd $D && sha256sum *.lean core.cnf) > $O/sources.sha256
(cd $R/cases/$SC && sha256sum in.cnf final.cnf final.lrat && grep -h "final:" refute.log) > $O/certificate.txt
gzip -9c $D/core.cnf > $O/core.cnf.gz
grep -h -A2 "axioms" $D/*Linked.log $D/*CoreMatch.log $D/*GeometryCore.log $D/*KernelTerminal.log 2>/dev/null | head -40 > $O/axioms.txt
# every module built, last receipt exit 0 with the current source hash
python3 - "$D" <<'PY' | tee $O/receipt-check.txt
import json, hashlib, sys, pathlib
d = pathlib.Path(sys.argv[1]); last = {}
for l in open(d / "receipts.jsonl"):
    r = json.loads(l); last[r["module"]] = r
bad = 0
for src in sorted(d.glob("*.lean")):
    m = src.stem
    if m == "FastRupDriver": continue
    r = last.get(m); h = hashlib.sha256(src.read_bytes()).hexdigest()
    if not r or r["exit"] != 0 or r["source_sha256"] != h or src.stat().st_size == 0:
        bad += 1; print("BAD", m)
print(f"modules {len(list(d.glob('*.lean'))) - 1} bad {bad}")
PY
