#!/usr/bin/env python3
"""Replay the shared-delta disjoint signed-square necessary condition."""
import argparse
from functools import lru_cache
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
INPUT = (
    ("nine149-wide-singleton-sieve-pilot/model-with-sieve.json",
     "90255c3fa55b6a444e3542e16d194fb4b4989c52d2aa781a1f069fbf3e4402c3"),
    ("nine149-wide-prefix-capacity-pilot/source-id000-m9.json",
     "0579f3860262c7b1a883f54f6760ff09798cb324427aa3d09623e83e8fa23881"),
)
CANDIDATES = (
    ("shared-delta-support/checked/result.json",
     "e2e677e45e562956f1595f615d8c915418c7d6ff372651bcbc91257ba7f5a4e6"),
    ("shared-delta-matching-cuts/candidate-after-cut-192.json",
     "0a8144d66ce05e5915623535ebf32ecb73bcfdcac958a9d94d08bb44d9254387"),
    ("shared-delta-multicut/rounds.json.gz",
     "2411b3cad64e79c3994d90c948c52f10ff4c127b9ab067996d3d1573f24ecc84"),
)


def pinned(path, checksum):
    blob = path.read_bytes()
    assert sha256(blob).hexdigest() == checksum, path
    return blob


def compatible(shift, root, signed):
    lo, hi = root
    return [(idx, a + shift, b + shift) for idx, a, b in signed
            if a + shift <= hi and lo <= b + shift]


def square_hypergraph(slots, top, d1, d2):
    """Use doubled coordinates throughout; return top-rooted and ordinary masks."""
    magnitudes = [(2 * lo, 2 * hi) for lo, hi in slots]
    signed = [(i, a, b) for i, (u, v) in enumerate(magnitudes)
              for a, b in ((u, v), (-v, -u))]
    positive = [(i, a, b) for i, (a, b) in enumerate(magnitudes)]
    top_edges, other_edges = set(), set()
    for i, corner in enumerate(magnitudes):
        # The central orbit is all positive, with positive central root.
        options = positive if i == top else [v for v in signed if v[0] != top]
        neighbor = [compatible(shift, corner, options) for shift in (d1, d2, d1 + d2)]
        for (j, lo1, hi1), (k, lo2, hi2), (l, lo3, hi3) in product(*neighbor):
            nodes = {i, j, k, l}
            if len(nodes) == 4 and max(corner[0], lo1, lo2, lo3) <= min(corner[1], hi1, hi2, hi3):
                (top_edges if i == top else other_edges).add(sum(1 << node for node in nodes))
    return top_edges, other_edges


def exact_cover(size, first, rest):
    by_node = [tuple(sorted(e for e in rest if e & (1 << i))) for i in range(size)]

    @lru_cache(None)
    def finish(mask):
        if not mask:
            return ()
        candidates = min((tuple(e for e in by_node[i] if e & mask == e)
                          for i in range(size) if mask & (1 << i)), key=len)
        for e in candidates:
            sub = finish(mask ^ e)
            if sub is not None:
                return (e, *sub)
        return None

    full = (1 << size) - 1
    for e in sorted(first):
        sub = finish(full ^ e)
        if sub is not None:
            proof = (e, *sub)
            assert sum(x.bit_count() for x in proof) == size and sum(proof) == full
            return proof
    return None


def audit(slots, top):
    lows, highs = slots[top]
    others = [box for i, box in enumerate(slots) if i != top]
    lower_top = sorted((lo for lo, _ in others), reverse=True)
    upper_top = sorted((hi for _, hi in others), reverse=True)
    bounds = [(max(0, lows - hi), highs - lo) for hi, lo in zip(upper_top[:2], lower_top[:2])]
    (a, b), (c, d) = bounds
    stats = dict(atoms=0, top_square_atoms=0, local_support_atoms=0, exact_cover_atoms=0)
    full = (1 << len(slots)) - 1
    for d1, d2 in product(range(2*a, 2*b + 1), range(2*c, 2*d + 1)):
        if d1 > d2:
            continue
        stats["atoms"] += 1
        first, rest = square_hypergraph(slots, top, d1, d2)
        if not first:
            continue
        stats["top_square_atoms"] += 1
        covered = 0
        for e in first | rest:
            covered |= e
        if covered != full:
            continue
        stats["local_support_atoms"] += 1
        if exact_cover(len(slots), first, rest) is not None:
            stats["exact_cover_atoms"] += 1
    return {"half_grid_bounds": bounds, **stats}


def controls():
    powers = [(k, k) for k in range(1, 64, 2)]
    assert audit(powers, 31)["exact_cover_atoms"] == 1
    # This actual unsigned sign-sum family requires mixed signed corners.
    weights = [5, 6, 7, 9, 19, 38]
    values = {abs(sum(w*s for w,s in zip(weights, signs)))
              for signs in product((-1, 1), repeat=len(weights))}
    assert len(values) == 32 and min(values) > 0
    assert audit([(k, k) for k in sorted(values)], 31)["exact_cover_atoms"] == 1
    offsets = (0, 2, 3, 5, 6, 7, 8, 9, 11, 13, 19, 21, 23, 24, 25, 26, 27, 29, 30, 32)
    values = {100 + k for k in offsets} | {base + k for base in (400, 600, 800) for k in (0, 2, 6, 8)}
    assert len(values) == 32
    for delta in (2, 6):
        remaining = set(values)
        while remaining:
            a = min(remaining)
            remaining.remove(a)
            remaining.remove(a + delta)
    ordered = sorted(values)
    synthetic_slots = [(k, k) for k in ordered]
    top, other = square_hypergraph(synthetic_slots, 31, 4, 12)
    def incident(k):
        return {frozenset(v for i, v in enumerate(ordered) if e & (1 << i))
                for e in top | other if e & (1 << ordered.index(k))}
    # The unique squares through 103 and 107 both need 105 and 111.
    assert incident(103) == {frozenset((103, 105, 109, 111))}
    assert incident(107) == {frozenset((105, 107, 111, 113))}
    synthetic = audit(synthetic_slots, 31)
    assert [synthetic[k] for k in ("atoms", "top_square_atoms", "local_support_atoms", "exact_cover_atoms")] == [1, 1, 1, 0]
    print(json.dumps({"control": "synthetic: two perfect matchings and all local squares, but no disjoint cover", **synthetic}))


def slots_of(model, source, x):
    assert len(x) >= len(model["variables"])
    assert all(type(v) is int and 0 <= v <= u for v, u in zip(x, model["upper"]))
    assert all(sum(a * x[i] for i, a in row) <= b for row, b, _ in model["rows"])
    keys = list(source["ranges"])
    boxes = [tuple(sorted(source["orient"][k] * int(v) for v in source["ranges"][k])) for k in keys]
    name_to_id = {name: idx for idx, name in enumerate(model["variables"])}
    boxes.extend(tuple(box[:2]) for i, box in enumerate(model["cells"])
                 if x[name_to_id[f"cell[{i}] mass"]])
    assert len(boxes) == 32 and all(0 < lo <= hi for lo, hi in boxes)
    return boxes, keys.index("1")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prior", type=Path, help="root of prior singleton model archive")
    parser.add_argument("--candidate-source", type=Path, default=HERE.parent,
                        help="repository integer-gap directory containing prior candidates")
    parser.add_argument("--candidate", type=Path, action="append", default=[])
    parser.add_argument("--continuation", type=Path, default=HERE / "rounds-after-162.json.gz",
                        help="pinned continuation archive with the two newer candidates")
    args = parser.parse_args()
    controls()
    model, source = [json.loads(pinned(args.prior / path, tag)) for path, tag in INPUT]
    raw1, raw2, raw3 = [pinned(args.candidate_source / path, tag) for path, tag in CANDIDATES]
    payload = [(path, json.loads(raw)["integers"]) for (path, _), raw in zip(CANDIDATES, (raw1, raw2))]
    payload.extend((f"multicut round {t['round']}", t["integer_candidate"])
                   for t in json.loads(gzip.decompress(raw3))["trials"][2:])
    raw4 = pinned(args.continuation, "b10e063a259fc9d116fdcc2f1dba5b4ac2d7b53de67e49dc8eaef81057f1e01a")
    payload.extend((f"post-162 round {t['round']}", t["integer_candidate"])
                   for t in json.loads(gzip.decompress(raw4))["trials"][4:])
    payload.extend((str(p), json.loads(p.read_bytes())["integers"]) for p in args.candidate)
    for name, x in payload:
        print(json.dumps({"profile": name, **audit(*slots_of(model, source, x))}, sort_keys=True))


if __name__ == "__main__":
    main()
