"""Exact finite local certificates for the four-vacancy classification."""
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import json

from verify import transfer

RING = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))


def neighbors(p):
    return {(p[0] + x, p[1] + y) for x, y in RING}


def distance(p, q):
    x, y = p[0]-q[0], p[1]-q[1]
    return max(abs(x), abs(y), abs(x+y))


def orientations(points):
    """All rigid lattice motions, translated to lexicographic minimum (0,0)."""
    images = set()
    for _ in range(6):
        for reflected in (points, [(y, x) for x, y in points]):
            a, b = min(reflected)
            images.add(tuple(sorted((x-a, y-b) for x, y in reflected)))
        points = [(-y, x+y) for x, y in points]
    return images


def connected_shapes():
    shapes = {((0, 0),)}
    for _ in range(3):
        grown = set()
        for shape in shapes:
            near = set().union(*(neighbors(p) for p in shape))
            near.update(set().union(*(neighbors(q) for q in near)))
            for new in near-set(shape):
                grown.add(min(orientations((*shape, new))))
        shapes = grown
    return sorted(shapes)


def face_bound(holes):
    pairs = sum(distance(p, q) == 1 for p, q in combinations(holes, 2))
    faces = sum(all(distance(p, q) == 1 for p, q in combinations(tri, 2))
                for tri in combinations(holes, 3))
    # Relative to -N, energy and the number of deleted pairs have equal parity.
    lower = pairs - 2*(faces//2)
    if faces:
        return lower
    graph = defaultdict(set)
    for x, y in holes:
        ring = [(x+a, y+b) for a, b in RING]
        for u, v in zip(ring, ring[1:]+ring[:1]):
            if u not in holes and v not in holes:
                graph[u].add(v)
                graph[v].add(u)
    labels = {}
    for root in graph:
        if root in labels:
            continue
        labels[root] = (root, 0)
        queue = [root]
        while queue:
            u = queue.pop()
            for v in graph[u]:
                expected = (root, 1-labels[u][1])
                if v not in labels:
                    labels[v] = expected
                    queue.append(v)
                elif labels[v] != expected:
                    return lower+2
    # Equal labels force equal spin even when the entire component is reversed.
    for u in labels:
        for v, w in combinations(neighbors(u) & labels.keys(), 2):
            if distance(v, w) == 1 and labels[u] == labels[v] == labels[w]:
                return lower+2
    return lower


def color(p):
    return (p[0]-p[1]) % 3


def trial_cost(holes, negative, flips):
    """Sum changes of the actual bonds incident on a deletion or spin flip."""
    assert holes.isdisjoint(flips)
    bonds = {tuple(sorted((p, q))) for p in holes | flips for q in neighbors(p)}
    cost = 0
    for p, q in bonds:
        old = 1 if (color(p) == negative) == (color(q) == negative) else -1
        new = 0 if p in holes or q in holes else old * (-1 if (p in flips) != (q in flips) else 1)
        cost += new-old
    return cost


def trials(holes, extra):
    for free in range(3):
        negative = (free+1) % 3
        affected = set().union(*(neighbors(p) for p in holes)) - holes
        flips = {p for p in affected if color(p) == free and
                 sum(1 if color(q) != negative else -1 for q in neighbors(p)-holes) > 0}
        yield negative, flips
    if extra:
        yield extra


def classify():
    rows = json.loads(Path(__file__).with_name("spin-patches.json").read_text())
    patches = {tuple(map(tuple, shape)): (c, set(map(tuple, flips))) for shape,c,flips in rows}
    motif = min(orientations(((0,0),(2,0),(0,2))))
    shapes = connected_shapes()
    assert len(shapes) == 127 and patches.keys() <= set(shapes)
    corrections = []
    for shape in shapes:
        holes = set(shape)
        lower = face_bound(holes)
        # For L >= 12, span <= 10 excludes interaction with a periodic image.
        for negative, flips in trials(holes, patches.get(shape)):
            points = holes | flips
            span = max(max(v)-min(v) for v in zip(*points))
            if span <= 10 and trial_cost(holes, negative, flips) == lower:
                break
        else:
            raise AssertionError(f"No matching spin witness for {shape}")
        wrapped = [(x % 9, y % 9) for x, y in shape]
        assert transfer(9, wrapped) == -81+lower, shape
        pairs = sum(distance(u,v) == 1 for u,v in combinations(holes,2))
        triples = sum(min(orientations(s)) == motif for s in combinations(holes,3))
        correction = lower-pairs-2*triples
        if correction:
            corrections.append((shape, correction, len(orientations(shape))))
    for shape, correction, multiplicity in corrections:
        print(f"{shape}: fourth-order cost {correction:+d} J, {multiplicity} orientations")
    assert corrections == [
        (((0,0),(0,1),(0,2),(2,0)), -2, 6),
        (((0,0),(0,1),(1,-1),(1,0)), -2, 3),
        (((0,0),(0,1),(2,-2),(2,1)), 2, 6),
        (((0,0),(0,2),(2,-2),(2,0)), -2, 3),
    ]
    quartic = sum(c*k for _,c,k in corrections)
    assert quartic == -12
    print(f"127 connected classes certified and independently minimized on 9x9; quartic coefficient {quartic}")


if __name__ == "__main__":
    classify()
