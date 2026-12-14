"""Build independent groups of unit proofs with kernel-checked prefix reuse."""

import argparse
from collections import defaultdict
from pathlib import Path
import subprocess
import sys

from check_ledger_keys import expected
from check_support import cases

HERE = Path(__file__).resolve().parent


def groups(count):
    if not 1 <= count <= 147:
        raise ValueError("invalid group count")
    tables = {s: list(cases(s)) for s in (1, 2)}
    families = defaultdict(list)
    for index, (key, stage) in enumerate(sorted(expected())):
        if stage == "unit":
            s, row = key
            families[s, tables[s][row][2]].append((index, s, row))
    bins = [[] for _ in range(count)]
    for family in sorted(families.values(), key=len, reverse=True):
        # Keep most equal-degree prefixes together while bounding the
        # work assigned to any one runner.
        width = (147 + count - 1) // count
        for start in range(0, len(family), width):
            part = family[start:start+width]
            group = min(bins, key=len)
            for i, job in enumerate(part):
                share = None
                if i:
                    share = part[0][0], 328
                elif group:
                    share = group[0][0][0], 272
                group.append((job, share))
    indices = [job[0] for group in bins for job, _ in group]
    if len(indices) != 147 or len(set(indices)) != 147:
        raise ValueError("invalid unit inventory")
    return bins


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("group", type=int)
    parser.add_argument("groups", type=int)
    parser.add_argument("dest", type=Path)
    args = parser.parse_args()
    if not 0 <= args.group < args.groups:
        parser.error("group out of range")
    jobs = groups(args.groups)[args.group]
    print("Indices", [key[0] for key, _ in jobs], flush=True)
    for (idx, side, row), share in jobs:
        command = [sys.executable, "-u", str(HERE / "link_unit.py"),
                   str(idx), str(side), str(row), str(args.dest)]
        if share:
            command += ["--share", *map(str, share)]
        subprocess.run(command, check=True)
    print(f"Linked {len(jobs)} unit formulas in group {args.group}", flush=True)


if __name__ == "__main__":
    main()
