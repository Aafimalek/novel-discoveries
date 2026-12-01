#!/usr/bin/env python3
"""Exercise slice certificates and the coverage ledger without a search solver."""
import argparse
from fractions import Fraction
import gzip
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from coverage_ledger import DOMAINS, MODELS_SHA, audit, make_ledger, read_models, union_on_domain


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("models", type=Path)
    args = parser.parse_args()
    models = read_models(args.models)
    domain = DOMAINS["high6"]
    assert union_on_domain(domain, [(6, 9), (9, 61)]) == [domain]
    assert union_on_domain(domain, [(6, 9), (10, None)]) == [(6, 9), (10, 61)]
    assert union_on_domain(domain, [(6, 9), (Fraction(19, 2), 61)]) == [(6, 9), (Fraction(19, 2), 61)]
    print("Exact interval controls passed: shared endpoint, integer gap, half-integer gap.")

    duty = "W000-high6"
    rows = models[duty]["rows"]
    indices = [rows.index([[0] * 6 + tail, rhs])
               for tail, rhs in (([-1, 0, 0], -88), ([0, 1, -1], -1), ([0, 0, 1], 150))]
    # These rows and e >= 62 give a root contradiction, entirely outside
    # the model's verified e <= 61 domain.
    indices.append(len(rows))
    tree = {"farkas": [[["src", i], "1"] for i in indices]}
    cases = (
        ([62, 62], "verified", "exact singleton outside the domain"),
        ([62, None], "verified", "unbounded slice outside the domain"),
        ([61, 62], "rejected", "weakened lower bound"),
        ([62, 61], "rejected", "reversed endpoints"),
        ([True, 63], "rejected", "boolean lower endpoint"),
        ([62.0, 63], "rejected", "float lower endpoint"),
        (None, "rejected", "explicit null slice header"),
    )
    with TemporaryDirectory() as scratch:
        cert = Path(scratch) / "control.json.gz"
        for sl, expected, name in cases:
            document = {"models_sha256": MODELS_SHA, "duty": duty, "slice": sl, "tree": tree}
            blob = gzip.compress(json.dumps(document).encode(), mtime=0)
            cert.write_bytes(blob)
            record = audit(args.models, models, cert, hashlib.sha256(blob).hexdigest(), 3)
            assert record["status"] == expected, (name, record)
            summary = make_ledger(models, [record])["summary"]
            assert summary["closed_branch_models"] == 0
            print(f"{name}: {expected}, no model credit")


if __name__ == "__main__":
    main()
