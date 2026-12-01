#!/usr/bin/env python3
"""Generate a five-colour CNF or independently check a five-colour witness."""

from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path

from exact_g510 import EG, pinned_calibration


def read_model(path, variables):
    assigned = {}
    satisfiable = False
    terminated = False
    for line in path.read_text().splitlines():
        if line == "s SATISFIABLE":
            satisfiable = True
        fields = line.split()
        if not fields or fields[0] != "v":
            continue
        for lit in map(int, fields[1:]):
            if terminated:
                raise ValueError("unexpected value after model terminator")
            if lit == 0:
                terminated = True
                continue
            i = abs(lit)
            if i in assigned or i > variables:
                raise ValueError(f"invalid or repeated variable {i}")
            assigned[i] = lit > 0
    if not satisfiable or not terminated or len(assigned) != variables:
        raise ValueError("expected a full terminating SAT assignment")
    return [next(c for c in range(5) if assigned[5 * v + c + 1]) for v in range(variables // 5)]


def check_colouring(points, edges, colours):
    if len(colours) != len(points) or any(type(c) is not int or not 0 <= c < 5 for c in colours):
        raise ValueError("expected one colour with index 0–4 for each point")
    if any(colours[i] == colours[j] for i, j in edges):
        raise ValueError("the witness has a monochromatic unit pair")
    print(f"independently checked all {len(edges)} unit pairs; "
          f"class sizes {[colours.count(c) for c in range(5)]}")


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("vertices", type=Path)
    p.add_argument("edges", type=Path)
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("--cnf", type=Path)
    group.add_argument("--model", type=Path)
    group.add_argument("--colours", type=Path)
    p.add_argument("--write", type=Path)
    args = p.parse_args()
    if args.write and not args.model:
        p.error("--write requires --model")
    points, edges, _ = pinned_calibration(args.vertices, args.edges)
    if args.cnf:
        cnf = EG.cnf_text(len(points), edges, 5, [(0, 0), (3, 1), (4, 2)]).encode("ascii")
        args.cnf.write_bytes(cnf)
        print(f"five-colour CNF SHA-256 {sha256(cnf).hexdigest()}")
        return
    if args.model:
        colours = read_model(args.model, 5 * len(points))
        if tuple(colours[i] for i in (0, 3, 4)) != (0, 1, 2):
            raise ValueError("model did not honour the pinned triangle")
    else:
        colours = json.loads(args.colours.read_bytes())
    check_colouring(points, edges, colours)
    if args.write:
        args.write.write_bytes((json.dumps(colours, separators=(",", ":")) + "\n").encode("ascii"))


if __name__ == "__main__":
    main()
