#!/usr/bin/env python3
"""Build a finite unit-distance lift of the characteristic-three norm graph."""

from argparse import ArgumentParser
from collections import Counter, deque
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
BALL = spec_from_file_location(
    "cyclotomic_ball", HERE.parent / "cyclotomic-additive-ball" / "replay.py"
)
ball = module_from_spec(BALL)
BALL.loader.exec_module(ball)
K = 6
ONE = (1, 0, 0, 0, 0, 0)


def reduced(p):
    return tuple((x - p[6]) % 3 for x in p[:6])


def mul(a, b):
    # In Z/3[X]/(Phi_7), X^7=1 and X^6 is minus the sum of X^0,...,X^5.
    p = [0] * 7
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            p[(i + j) % 7] += x * y
    return reduced(p)


def power(a, exponent):
    acc = ONE
    while exponent:
        if exponent % 2:
            acc = mul(acc, a)
        exponent //= 2
        a = mul(a, a)
    return acc


def conjugate(v):
    p = [0] * 7
    for i, x in enumerate(v):
        p[-i % 7] = x
    return reduced(p)


def residue(v):
    # zeta_42 goes to -X^-1. The denominator 7 is one modulo three.
    p = [0] * 7
    for i, x in enumerate(v):
        p[-i % 7] += x if i % 2 == 0 else -x
    return reduced(p)


def plus(a, b):
    return tuple((x + y) % 3 for x, y in zip(a, b))


def canon_json(obj):
    return json.dumps(obj, separators=(",", ":"), ensure_ascii=True).encode("ascii")


def field_rows():
    residues = list(product(range(3), repeat=K))
    norm_one = {r for r in residues if power(r, 28) == ONE}
    assert norm_one == {r for r in residues if mul(r, conjugate(r)) == ONE}
    assert len(norm_one) == 28
    assert not any(residue(ball.rem42(seed)) != residue(seed)
                   for seed in ([0] * i + [1] for i in range(42)))
    return residues, norm_one


def quotient_spectrum(residues, norm_one):
    directions = [v for v in norm_one if v < tuple(-x % 3 for x in v)]
    assert len(directions) == 14
    orthogonal_counts = [sum(sum(x * y for x, y in zip(label, direction)) % 3 == 0
                             for direction in directions) for label in residues]
    spectrum = Counter(3 * count - len(directions) for count in orthogonal_counts)
    assert spectrum[28] == 1 and min(spectrum) == -8
    print(f"quotient adjacency spectrum {dict(sorted(spectrum.items()))}", flush=True)


def geodesic_section(reps, ordered_steps):
    start = (0,) * K
    base = {start: (0,) * ball.K}
    depth = {start: 0}
    pending = deque([start])
    while pending:
        u = pending.popleft()
        for step in ordered_steps:
            v = plus(u, step)
            if v in base:
                continue
            base[v] = ball.add(base[u], reps[step])
            depth[v] = depth[u] + 1
            pending.append(v)
    return base, depth


def lift(reverse_section=False):
    residues, norm_one = field_rows()
    quotient_spectrum(residues, norm_one)
    directions = ball.complete_directions()
    catalogue = HERE.parent / "g449/prime-seven-catalogue/denominator-seven-directions.tsv"
    rows = [tuple(map(int, line.split())) for line in catalogue.read_text().splitlines()[1:]]
    prior = {tuple(x * (7 // den) for x in coeff) for _, den, *coeff in rows}
    unoriented = sorted(v for v in directions if v < ball.neg(v))
    assert len(prior) == 273 and prior == set(unoriented)

    reps = {}
    steps = [(v, level) for v, level in directions.items() if abs(level) <= 1]
    for v, _ in sorted(steps, key=lambda item: (sum(map(abs, item[0])), item[0])):
        r = residue(v)
        if r not in reps:
            reps[r] = v
            reps[tuple(-x % 3 for x in r)] = ball.neg(v)
    assert set(reps) == norm_one

    # Lift each residue along a shortest path and add the star at every lift.
    ordered_steps = sorted(reps)
    base, depth = geodesic_section(reps, ordered_steps)
    assert set(base) == set(residues) and all(residue(v) == r for r, v in base.items())
    assert len(set(base.values())) == len(base)
    centers = set(base.values())
    if reverse_section:
        reverse, reverse_depth = geodesic_section(reps, ordered_steps[::-1])
        assert reverse_depth == depth and all(residue(v) == r for r, v in reverse.items())
        centers.update(reverse.values())
    points = sorted(centers | {ball.add(v, d) for v in centers for d in reps.values()})
    index = {v: i for i, v in enumerate(points)}
    edges = [(i, j) for i, v in enumerate(points) for d in unoriented
             if (j := index.get(ball.add(v, d))) is not None]
    assert len(set(edges)) == len(edges) and all(j < i for i, j in edges)
    used = {ball.add(points[j], ball.neg(points[i])) for i, j in edges}
    assert all(ball.rem42(ball.norm_poly(v)) == (49,) + (0,) * (ball.K - 1) for v in used)

    images = [residue(v) for v in points]
    quotient = {tuple(sorted((v, plus(v, d)))) for v in residues for d in norm_one}
    assert len(quotient) == 10206
    image_edges = {tuple(sorted((images[i], images[j]))) for i, j in edges}
    assert image_edges == quotient
    adjacent = [set() for _ in points]
    for i, j in edges:
        adjacent[i].add(j)
        adjacent[j].add(i)
    seen = {0}
    pending = deque([0])
    while pending:
        v = pending.popleft()
        reached = adjacent[v] - seen
        seen.update(reached)
        pending.extend(reached)
    assert len(seen) == len(points)

    print(f"{len(centers)} canonical lifts, maximum residue distance {max(depth.values())}", flush=True)
    print(f"{len(points)} points; {len(edges)} edges; {len(used)} directions", flush=True)
    print(f"all {len(quotient)} quotient edges have a unit-distance lift", flush=True)
    print(f"graph SHA-256 {sha256(canon_json([points, sorted(edges)])).hexdigest()}", flush=True)
    return points, edges, adjacent, unoriented


def verify_colors(points, directions, colors, number):
    assert len(colors) == len(points)
    assert all(type(c) is int and 0 <= c < number for c in colors)
    by_color = [{v for v, c in zip(points, colors) if c == k} for k in range(number)]
    # Check same-color translations directly, independently of the edge list.
    assert all(ball.add(v, d) not in subset for subset in by_color
               for v in subset for d in directions)
    print(f"independently verified {number}-color class sizes {[len(s) for s in by_color]}")


def write_three_color_cnf(path, points, edges):
    with path.open("w", encoding="ascii", newline="\n") as fp:
        fp.write(f"p cnf {3 * len(points)} {len(points) + 3 * len(edges)}\n")
        for i in range(len(points)):
            fp.write(f"{3*i+1} {3*i+2} {3*i+3} 0\n")
        for i, j in sorted(edges):
            for color in range(1, 4):
                fp.write(f"{-3*i-color} {-3*j-color} 0\n")


def main():
    p = ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group()
    group.add_argument("--solve", type=int, choices=(3, 4, 5, 6))
    group.add_argument("--verify", type=Path)
    group.add_argument("--three-color-cnf", type=Path)
    p.add_argument("--reverse-section", action="store_true",
                   help="include the stars from both shortest-path tie orders")
    p.add_argument("--conflicts", type=int, default=20000)
    p.add_argument("--write", type=Path)
    args = p.parse_args()
    if args.write is not None and args.solve is None:
        p.error("--write requires --solve")
    points, edges, adjacent, directions = lift(args.reverse_section)
    contradiction = ball.diamond_obstruction(edges, adjacent)
    print(f"three-color diamond contradiction {contradiction}", flush=True)
    if args.three_color_cnf:
        write_three_color_cnf(args.three_color_cnf, points, edges)
    if args.verify:
        colors = json.loads(args.verify.read_bytes())
        verify_colors(points, directions, colors, max(colors) + 1)
    if args.solve is not None:
        colors = ball.solve(adjacent, edges, args.solve, args.conflicts, True)
        if colors is not None:
            verify_colors(points, directions, colors, args.solve)
            if args.write:
                args.write.write_bytes(canon_json(colors) + b"\n")


if __name__ == "__main__":
    main()
