#!/usr/bin/env python3
"""Generate and check a connected additive ball with first-order poles."""
from argparse import ArgumentParser
from hashlib import sha256
from heapq import heapify, heappop, heappush
from itertools import combinations_with_replacement
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "g449"))
from replay import K, N, norm_poly, rem42


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def neg(a):
    return tuple(-x for x in a)


def mul(a, b):
    product = [0] * (2 * K - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            product[i + j] += x * y
    return rem42(product)


def rotate(a):
    return rem42((0,) + a)


def complete_directions():
    """The unit directions in (1/7) Z[zeta], as numerator vectors."""
    first = (-8, -4, 2, 7, 1, -4, -6, 3, 3, 3, -5, -2)
    conjugate = [0] * N
    for i, q in enumerate(first):
        conjugate[-i % N] = q
    conjugate = rem42(conjugate)
    one = (1,) + (0,) * (K - 1)
    assert mul(first, conjugate) == (49,) + (0,) * (K - 1)
    layers = {}
    for side, pole in [(1, first), (-1, conjugate)]:
        power = one
        for k in range(1, 7):
            power = mul(power, pole)
            divisor = 7 ** (k - 1)
            assert all(t % divisor == 0 for t in power)
            layers[side * k] = tuple(t // divisor for t in power)
    layers[0] = (7,) + (0,) * (K - 1)
    directions = {}
    for level, num in layers.items():
        for _ in range(N):
            assert num not in directions and rem42(norm_poly(num)) == (49,) + (0,) * (K - 1)
            directions[num] = level
            num = rotate(num)
        assert num == layers[level]
    return directions


def additive_ball(directions, pole_limit):
    zero = (0,) * K
    step = {v for v, level in directions.items() if abs(level) <= pole_limit}
    return sorted({zero, *step, *(add(x, y) for x, y in combinations_with_replacement(sorted(step), 2))})


def build_graph(pole_limit):
    directions = complete_directions()
    catalogue = HERE.parent / "g449/prime-seven-catalogue/denominator-seven-directions.tsv"
    rows = [tuple(map(int, line.split())) for line in catalogue.read_text().splitlines()[1:]]
    prior = {tuple(x * (7 // den) for x in coeff) for _, den, *coeff in rows}
    assert len(prior) == 273 and prior == {v for v in directions if v < neg(v)}
    points = additive_ball(directions, pole_limit)
    index = {v: i for i, v in enumerate(points)}
    steps = sorted(v for v in directions if v < neg(v))
    edges = sorted((i, j) for i, v in enumerate(points) for step in steps
                   if (j := index.get(add(v, step))) is not None)
    assert len(set(edges)) == len(edges) and all(j < i for i, j in edges)
    used = {add(points[j], neg(points[i])) for i, j in edges}
    assert all(rem42(norm_poly(v)) == (49,) + (0,) * (K - 1) for v in used)
    adjacent = [set() for _ in points]
    for i, j in edges:
        adjacent[i].add(j)
        adjacent[j].add(i)
    seen = {0}
    todo = [0]
    while todo:
        v = todo.pop()
        new = adjacent[v] - seen
        seen.update(new)
        todo.extend(new)
    assert len(seen) == len(points)
    return points, edges, adjacent, used


def diamond_obstruction(edges, adjacent):
    """Triangles sharing an edge force all its common neighbors to agree."""
    parent = list(range(len(adjacent)))

    def root(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    for i, j in edges:
        common = sorted(adjacent[i] & adjacent[j])
        for v in common[1:]:
            parent[root(v)] = root(common[0])
    return next(([i, j] for i, j in edges if root(i) == root(j)), None)


def solve(adjacent, edges, number, budget, peel):
    from pysat.solvers import Cadical195

    def wire(v, c):
        return v * number + c + 1

    degrees = [len(ns) for ns in adjacent]
    remaining = set(range(len(adjacent)))
    heap = list(zip(degrees, range(len(adjacent)))) if peel else []
    heapify(heap)
    peeled = []
    while heap:
        degree, v = heappop(heap)
        if v not in remaining or degrees[v] != degree:
            continue
        if degree >= number:
            break
        remaining.remove(v)
        peeled.append(v)
        for w in adjacent[v] & remaining:
            degrees[w] -= 1
            heappush(heap, (degrees[w], w))
    if peel:
        print(f"{number}-core has {len(remaining)} vertices", flush=True)
    colors = [-1] * len(adjacent)
    if remaining:
        with Cadical195() as solver:
            for v in sorted(remaining):
                solver.add_clause([wire(v, c) for c in range(number)])
            for v, w in edges:
                if v in remaining and w in remaining:
                    for c in range(number):
                        solver.add_clause([-wire(v, c), -wire(w, c)])
            solver.conf_budget(budget)
            result = solver.solve_limited()
            print(f"search {number} colors, conflict budget {budget}, status {result}", flush=True)
            if result is not True:
                return None
            model = set(solver.get_model())
            for v in remaining:
                colors[v] = next(c for c in range(number) if wire(v, c) in model)
    for v in reversed(peeled):
        used = {colors[w] for w in adjacent[v]}
        colors[v] = next(c for c in range(number) if c not in used)
    return colors


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--pole-limit", type=int, choices=(1, 2, 3), default=1)
    p.add_argument("--verify", type=Path)
    p.add_argument("--solve", type=int, choices=(4, 5, 6))
    p.add_argument("--conflicts", type=int, default=20000)
    p.add_argument("--unpeeled", action="store_true")
    p.add_argument("--write", type=Path)
    args = p.parse_args()
    points, edges, adjacent, used = build_graph(args.pole_limit)
    graph = json.dumps([points, edges], separators=(",", ":")).encode()
    print(f"{len(points)} vertices; {len(edges)} edges; {len(used)} unoriented edge directions")
    print(f"graph SHA-256 {sha256(graph).hexdigest()}")
    print(f"three-color diamond contradiction {diamond_obstruction(edges, adjacent)}")
    colors = json.loads(args.verify.read_text()) if args.verify else None
    if args.solve:
        colors = solve(adjacent, edges, args.solve, args.conflicts, not args.unpeeled)
        if colors is None:
            return
        if args.write:
            args.write.write_text(json.dumps(colors, separators=(",", ":")) + "\n", encoding="ascii")
    if colors is not None:
        assert len(colors) == len(points)
        assert all(type(c) is int and 0 <= c < 6 for c in colors)
        assert all(colors[i] != colors[j] for i, j in edges)
        print(f"independently checked color classes {[colors.count(c) for c in sorted(set(colors))]}")


if __name__ == "__main__":
    main()
