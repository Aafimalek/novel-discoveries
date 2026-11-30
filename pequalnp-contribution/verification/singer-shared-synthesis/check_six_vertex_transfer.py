#!/usr/bin/env python3
"""Compare the compiled game worth with formula tables on all six-bit witness pairs."""

from argparse import ArgumentParser
from itertools import product
from pathlib import Path
import subprocess


def evaluate(binary, rows):
    data = "".join(" ".join(map(str, row)) + "\n" for row in rows).encode()
    return subprocess.run([binary.resolve()], input=data, capture_output=True,
                          timeout=12, check=True).stdout.splitlines()


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("game_control", type=Path)
    parser.add_argument("formula_tables", type=Path)
    args = parser.parse_args()
    targets = (659, 692, 1880)
    rows = list(product(targets, range(64), range(64)))
    computed = evaluate(args.game_control, rows)
    reference = evaluate(args.formula_tables, ((g, 0, a, b) for g, a, b in rows))
    for key, result, exact in zip(rows, computed, reference, strict=True):
        graph, _, witness_ok, _ = map(int, exact.split())
        if graph != key[0] or int(result) != 1 - witness_ok:
            raise ValueError(f"game transfer disagrees on {key}")
    others = list(product((0, 61, 121, 122), range(64), range(64)))
    if evaluate(args.game_control, others) != [b"0"] * len(others):
        raise ValueError("outside-graph control was incorrectly charged")
    print(f"{len(rows)} exhaustive witness-pair controls and {len(others)} outside-graph controls passed.")


if __name__ == "__main__":
    main()
