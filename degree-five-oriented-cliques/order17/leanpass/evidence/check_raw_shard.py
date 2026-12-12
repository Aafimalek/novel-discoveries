"""Prove UNSAT for all original final-branch DIMACS formulas in a shard."""

import argparse
import json
from pathlib import Path

from check_kernel_blocks import check
from lift_core import transport


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("prepared", type=Path)
    args = parser.parse_args()
    expected = {(r["a"], r["case"], r["b"]): r["raw_sha256"] for r in
                json.loads(Path(__file__).with_name("stage3-exits.json").read_text())}
    for line in (args.archive / "results.jsonl").read_text().splitlines():
        row = json.loads(line)
        key = tuple(row[k] for k in ("a", "case", "b"))
        if row["result"] != "unsat_lrat_checked" or row["raw_sha256"] != expected[key]:
            raise ValueError(f"unexpected archive record for {key}")
        stem = args.prepared / ("case-" + "-".join(map(str, key)))
        dest = stem / "original"
        raw = dest / "complete.cnf"
        digest = transport(*key, stem, dest, raw_output=raw)
        if digest != expected[key]:
            raise ValueError(f"regenerated raw DIMACS differs for {key}")
        check(dest / "core.cnf", dest / "core.lrat", "raw_" + "_".join(map(str, key)),
              750, raw)


if __name__ == "__main__":
    main()
