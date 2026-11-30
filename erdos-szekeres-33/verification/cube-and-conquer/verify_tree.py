#!/usr/bin/env python3
"""Check decision-tree coverage by cancelling opposite sibling paths."""
import argparse
from collections import defaultdict
from pathlib import Path


def read_paths(source, variables):
    paths = []
    for number, line in enumerate(source.read_text(encoding="ascii").splitlines(), 1):
        fields = line.split()
        if not fields:
            continue
        if "0" not in fields:
            raise ValueError(f"line {number} has no decision terminator")
        end = fields.index("0")
        if fields[end + 1:] not in ([], ["c", "missing"], ["c", "rup"]):
            raise ValueError(f"line {number} has unexpected data after the decisions")
        path = tuple(map(int, fields[:end]))
        if any(not 1 <= abs(literal) <= variables for literal in path):
            raise ValueError(f"line {number} uses a variable outside 1..{variables}")
        if len({abs(literal) for literal in path}) != len(path):
            raise ValueError(f"line {number} repeats a variable")
        paths.append(path)
    return paths


def verify_paths(paths):
    if not paths:
        raise ValueError("empty leaf list")
    levels = defaultdict(set)
    for path in paths:
        if path in levels[len(path)]:
            raise ValueError(f"duplicate leaf {path}")
        levels[len(path)].add(path)
    depth = max(levels)
    internal = 0
    for level in range(depth, 0, -1):
        siblings = defaultdict(list)
        for path in levels[level]:
            siblings[path[:-1]].append(path[-1])
        for parent, children in siblings.items():
            if len(children) != 2 or children[0] != -children[1]:
                raise ValueError(f"incomplete or inconsistent sibling pair at {parent}")
            if parent in levels[level - 1]:
                raise ValueError(f"prefix {parent} is both a leaf and an inner node")
            levels[level - 1].add(parent)
            internal += 1
    if levels[0] != {()}:
        raise ValueError("the tree did not reduce to its common root")
    return depth, internal


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("leaves", type=Path)
    parser.add_argument("--variables", type=int, required=True)
    args = parser.parse_args()
    paths = read_paths(args.leaves, args.variables)
    depth, internal = verify_paths(paths)
    print(f"Checked {len(paths)} leaves, {internal} inner nodes, maximum depth {depth}")


if __name__ == "__main__":
    main()
