#!/usr/bin/env python3
"""Check the exact close-fold reduction and certificate format controls."""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from close_fold import audit_grouping, supported
from coverage_ledger import audit, read_models


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("models", type=Path)
    args = parser.parse_args()
    models = read_models(args.models)
    original, constant, folded = audit_grouping()
    for model in models.values():
        assert supported(model) == (model["branch"] == "close")
    print(f"Exact grouping verified {original} original forms, {constant} automatic, {folded} folded.")
    print("Fold preconditions verified for all 49 close models and rejected for all 244 wide models.")

    archive = Path(__file__).resolve().with_name("certs") / "C003.json.gz"
    blob = archive.read_bytes()
    assert sha256(blob).hexdigest() == "f89ee2943baa56c152eac03249998915c1b1cf6f40b3fe07b1685bd7a8adf458"
    old = json.loads(gzip.decompress(blob))
    fold = [1, 0, 0, 0, 0, 0, 0]
    x1_lower = models["C003"]["rows"].index([[-1] + [0] * 8, -3])
    inherited = old["tree"]
    with TemporaryDirectory() as scratch:
        cert = Path(scratch) / "control.json.gz"
        for name, duty, sign, expected in (
            ("close folded split", "C003", -1, "verified"),
            ("wide model folded split", "W000-high6", -1, "rejected"),
            ("folded row from wrong branch", "C003", 1, "rejected"),
        ):
            negative = {"farkas": [[["src", x1_lower], "1"], [["fold", fold, sign], "1"]]}
            tree = {"fold": fold, "pos": inherited, "neg": negative}
            blob = gzip.compress(json.dumps({**old, "duty": duty, "tree": tree}).encode(), mtime=0)
            cert.write_bytes(blob)
            rec = audit(args.models, models, cert, sha256(blob).hexdigest(), 4)
            assert rec["status"] == expected, (name, rec)
            if expected == "verified":
                assert rec["leaves"] == 1772
            print(f"{name}: {expected}")


if __name__ == "__main__":
    main()
