#!/usr/bin/env python3
"""Replay the pinned G510 positive LRAT hints by literal propagation."""

import argparse
from hashlib import file_digest
from pathlib import Path


CNF_SHA = "402a62b9e2c4fabdecf8668d9df85f41c2011f2e3b17697cfa424d82ae8723e9"
LRAT_SHA = "183e86129ff6f2d90fb772b7afadd0d1341f95f1a482867129509b2af6cf20b1"


def check_digest(path, expected):
    with path.open("rb") as stream:
        actual = file_digest(stream, "sha256").hexdigest()
    if actual != expected:
        raise ValueError(f"unexpected SHA-256 for {path.name}")
    print(f"{actual}  {path.name}")


def read_dimacs(path):
    with path.open("rb") as stream:
        if stream.readline().split() != [b"p", b"cnf", b"2040", b"10529"]:
            raise ValueError("unexpected G510 DIMACS header")
        clauses = {}
        for number, line in enumerate(stream, 1):
            *clause, end = map(int, line.split())
            if end != 0 or not all(1 <= abs(lit) <= 2040 for lit in clause):
                raise ValueError(f"malformed DIMACS clause {number}")
            clauses[number] = tuple(clause)
    if len(clauses) != 10529:
        raise ValueError("unexpected DIMACS clause count")
    return clauses


def propagate(clauses, target, hints):
    """Under falsification of the target, each hint is unit or contradictory."""
    falsified = set(target)
    for index, hint in enumerate(hints):
        remaining = [lit for lit in clauses[hint] if lit not in falsified]
        if not remaining:
            if index + 1 != len(hints):
                raise ValueError(f"conflicting hint {hint} precedes other hints")
            return
        if len(remaining) != 1:
            raise ValueError(f"hint {hint} has more than one non-falsified literal")
        falsified.add(-remaining[0])
    raise ValueError("no conflicting hint")


def replay(clauses, source):
    last_addition = len(clauses)
    additions = hints_used = 0
    proved_empty = False
    for line in source:
        row = line.split()
        if len(row) < 3 or row[-1] != b"0":
            raise ValueError("malformed LRAT row")
        if row[1] == b"d":
            for identifier in map(int, row[2:-1]):
                clauses.pop(identifier, None)
            continue
        identifier = int(row[0])
        if proved_empty or identifier <= last_addition:
            raise ValueError(f"unexpected addition ID {identifier}")
        stop = row.index(b"0", 1)
        target = tuple(map(int, row[1:stop]))
        hints = tuple(map(int, row[stop + 1:-1]))
        if not hints or any(hint <= 0 or hint not in clauses for hint in hints):
            raise ValueError(f"nonpositive, nonlive, or missing hint at {identifier}")
        try:
            propagate(clauses, target, hints)
        except ValueError as error:
            raise ValueError(f"addition {identifier}: {error}") from error
        clauses[identifier] = target
        last_addition = identifier
        additions += 1
        hints_used += len(hints)
        proved_empty = not target
    if not proved_empty:
        raise ValueError("no derivation of the empty clause")
    return additions, hints_used, last_addition


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cnf", type=Path)
    parser.add_argument("lrat", type=Path)
    args = parser.parse_args()
    check_digest(args.cnf, CNF_SHA)
    check_digest(args.lrat, LRAT_SHA)
    with args.lrat.open("rb") as source:
        additions, hints, endpoint = replay(read_dimacs(args.cnf), source)
    if (additions, hints, endpoint) != (41633, 2302997, 80607):
        raise ValueError(f"unexpected replay totals {(additions, hints, endpoint)}")
    print(f"Checked {additions} RUP additions, {hints} hints, and empty clause {endpoint}.")


if __name__ == "__main__":
    main()
