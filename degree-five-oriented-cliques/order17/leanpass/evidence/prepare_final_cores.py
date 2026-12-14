"""Prepare one Lean kernel replay module per archived final branch."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()

    rows = [json.loads(line) for line in (args.archive / "results.jsonl").read_text().splitlines()]
    if not rows:
        raise ValueError("empty archive")
    args.output.mkdir(parents=True, exist_ok=True)
    keys = set()
    for row in rows:
        key = tuple(row[field] for field in ("a", "case", "b"))
        if (not all(type(n) is int and n >= 0 for n in key) or key in keys
                or row["result"] != "unsat_lrat_checked"):
            raise ValueError(f"unexpected branch {key}")
        keys.add(key)
        slug = "case-" + "-".join(map(str, key))
        module = "Core" + "_".join(map(str, key))
        theorem = "branch_" + "_".join(map(str, key))
        stem = args.archive / slug
        subprocess.run([
            sys.executable, str(Path(__file__).with_name("compact_rup.py")),
            str(stem.with_suffix(".cnf.gz")), str(stem.with_suffix(".lrat.gz")),
            str(args.output / slug), "--trim-hints", "--split-threshold", "2048",
        ], check=True)
        source = f'''import Order17KernelRup

set_option maxRecDepth 100000
set_option maxHeartbeats 0

factored_order17_rup {theorem}
  (include_str "{slug}/core.cnf") (include_str "{slug}/core.lrat")

#print axioms {theorem}
'''
        (args.output / f"{module}.lean").write_text(source, newline="\n")
        for name in ("core.cnf", "core.lrat", "input-ids.json"):
            digest = hashlib.sha256((args.output / slug / name).read_bytes()).hexdigest()
            print(f"{digest}  {slug}/{name}", flush=True)


if __name__ == "__main__":
    main()
