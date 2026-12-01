#!/usr/bin/env python3
"""Combine the pinned 15 archived replay receipts with the exact C039 receipt."""
import argparse
from collections import Counter
import gzip
from hashlib import sha256
import json
from pathlib import Path

from coverage_ledger import MODELS_SHA, make_ledger, read_models

HERE = Path(__file__).resolve().parent
OLD_SHA = "9c9f7c87ae1e5abb8205ea244d353157e451ecebc46f3e85ff8ffb6b69d88caf"
C039_SHA = "361afaf3318a1e6b328ec4c725888ebf83e174a78c020d6f789b00028f023ab8"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("models", type=Path)
    args = parser.parse_args()
    models = read_models(args.models)
    archived = (HERE / "ledger-all-15.json.gz").read_bytes()
    assert sha256(archived).hexdigest() == OLD_SHA
    old = json.loads(gzip.decompress(archived))
    assert old["models_sha256"] == MODELS_SHA
    prior = old["certificates"]
    manifest = dict(line.split(maxsplit=1)[::-1] for line in
                    (HERE / "certs" / "SHA256SUMS").read_text().splitlines())
    assert len(prior) == 15 and len(manifest) == 16
    assert all(x["status"] == "verified" and x["word"] == models[x["duty"]]["word"]
               and x["tree_sha256"] == manifest["*" + x["filename"]]
               for x in prior)
    assert sum(x["leaves"] for x in prior) == 338359
    assert manifest["*C039.json.gz"] == C039_SHA
    assert sha256((HERE / "certs" / "C039.json.gz").read_bytes()).hexdigest() == C039_SHA
    lines = (HERE / "logs" / "C039-closed.log").read_text().splitlines()
    reports = [json.loads(line) for line in lines if line.startswith('{"verified":')]
    new, = reports
    assert "checker_exit=0" in lines[-1]
    assert (new["verified"], new["duty"], new["slice"], new["tree_sha256"], new["leaves"]) == (
        True, "C039", None, C039_SHA, 13693)
    assert new["word"] == models["C039"]["word"]
    joined = make_ledger(models, [*prior, {**new, "filename": "C039.json.gz", "status": "verified"}])
    summary = joined["summary"]
    assert summary["closed_branch_models"] == summary["closed_duties"] == 16
    assert summary["closed_orientations"] == 0
    remaining = Counter(models[row["id"]]["branch"] for row in joined["branches"]
                        if not row["closed"])
    assert remaining == {"close": 33, "high6": 122, "low45": 122}
    orientation = {row["id"]: row["closed"] for row in joined["branches"]
                   if row["word"] == new["word"]}
    assert orientation == {"W039-low45": False, "W039-high6": False, "C039": True}
    print(f"Prior replay ledger SHA-256 {OLD_SHA}")
    print(f"C039 certificate SHA-256 {C039_SHA}")
    print(json.dumps({**summary, "remaining_by_branch": remaining,
                      "c039_orientation": orientation, "checked_leaves": 352052},
                     sort_keys=True))


if __name__ == "__main__":
    main()
