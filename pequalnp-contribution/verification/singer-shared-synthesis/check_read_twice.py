#!/usr/bin/env python3
"""Verify the finite pair-graph premises of the one-fanout obstruction."""

from itertools import combinations
from replay import problem


def main():
    positive, rejected, _, _ = problem(0)
    vertices = set(range(1, 13)) | set(range(14, 26))
    singleton = {v: 1 << v for v in vertices}
    positive = set(positive)
    edges = {v: set() for v in vertices}
    forbidden_pairs = 0
    for x, y in combinations(sorted(vertices), 2):
        pair = singleton[x] | singleton[y]
        in_rejection = any(row & pair == pair for row in rejected)
        assert in_rejection == (pair not in positive)
        if in_rejection:
            forbidden_pairs += 1
        else:
            edges[x].add(y)
            edges[y].add(x)

    assert all(edges[v] and any(row & singleton[v] for row in rejected) for v in vertices)
    assert all(len(edges[x] & edges[y]) <= 1 for x, y in combinations(vertices, 2))

    for omit in [None, *sorted(vertices)]:
        remaining = vertices - {omit}
        seed = min(remaining)
        reached = {seed}
        todo = [seed]
        while todo:
            v = todo.pop()
            new = edges[v] & remaining - reached
            reached.update(new)
            todo.extend(new)
        assert reached == remaining, omit
        count = sum(len(edges[v] & remaining) for v in remaining) // 2
        points = sum(v < 13 for v in remaining)
        assert 0 < count < points * (len(remaining) - points), omit

    print(f"{len(vertices)} active vertices; {len(positive)} incidence edges; "
          f"{forbidden_pairs} other pairs covered by rejected quadrangles")
    print("no four-cycles; all 24 vertex deletions remain connected and incomplete bipartite")


if __name__ == "__main__":
    main()
