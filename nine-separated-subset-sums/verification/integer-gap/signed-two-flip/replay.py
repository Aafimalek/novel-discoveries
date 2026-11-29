#!/usr/bin/env python3
"""Check signed rectangle support in exact rational arithmetic."""
import argparse
from collections import Counter
from fractions import Fraction
import gzip
import hashlib
from itertools import combinations, product
import json
from pathlib import Path
from subprocess import check_output

HERE = Path(__file__).resolve().parent
BASE = "bc098a9cea609f8fb552f10746b5a475e681a058"
PINS = {
    "nine149-wide-singleton-sieve-pilot/model-with-sieve.json":
        "90255c3fa55b6a444e3542e16d194fb4b4989c52d2aa781a1f069fbf3e4402c3",
    "nine149-wide-prefix-capacity-pilot/source-id000-m9.json":
        "0579f3860262c7b1a883f54f6760ff09798cb324427aa3d09623e83e8fa23881",
    "single": "e2e677e45e562956f1595f615d8c915418c7d6ff372651bcbc91257ba7f5a4e6",
    "matching": "0a8144d66ce05e5915623535ebf32ecb73bcfdcac958a9d94d08bb44d9254387",
    "rounds": "2411b3cad64e79c3994d90c948c52f10ff4c127b9ab067996d3d1573f24ecc84",
}


def pinned(path, key):
    raw = path.read_bytes()
    if not key.startswith("nine149-") and hashlib.sha256(raw).hexdigest() != PINS[key]:
        repo = HERE.parents[3]
        rel = path.relative_to(repo).as_posix()
        raw = check_output(["git", "-C", str(repo), "show", f"{BASE}:{rel}"])
    assert hashlib.sha256(raw).hexdigest() == PINS[key], path
    return raw


def domain_rules(bounds):
    (a, b), (c, d) = bounds
    return [(-1, 0, -a), (1, 0, b), (0, -1, -c), (0, 1, d), (1, -1, 0)]


def square_rules(boxes, s, t):
    # The shifted signed intervals must have a common corner parameter.
    corners = ((0, 0), (s, 0), (0, t), (s, t))
    return [
        (u - x, v - y, hi - lo)
        for (lo, _), (x, y) in zip(boxes, corners)
        for (_, hi), (u, v) in zip(boxes, corners)
    ]


def evaluate(row, point):
    a, b, c = row
    x, y = point
    return a * x + b * y - c


def clip(polygon, rows):
    for row in rows:
        if not polygon:
            return []
        next_polygon = []
        for u, v in zip(polygon, polygon[1:] + polygon[:1]):
            fu, fv = evaluate(row, u), evaluate(row, v)
            if fu <= 0:
                next_polygon.append(u)
            if (fu < 0 < fv) or (fv < 0 < fu):
                scale = Fraction(fu, fu - fv)
                next_polygon.append(tuple(a + scale * (b - a) for a, b in zip(u, v)))
        polygon = next_polygon
    return polygon


def independent_feasible(rows):
    # The rectangular bounds make this closed polyhedron bounded. A
    # nonempty such subset of R^2 has a vertex on two nonparallel lines.
    for (a, b, c), (d, e, f) in combinations(rows, 2):
        den = a * e - b * d
        if den:
            pt = (Fraction(c * e - b * f, den), Fraction(a * f - c * d, den))
            if all(evaluate(row, pt) <= 0 for row in rows):
                return True
    return False


def signed(box):
    a, b = box
    return box, (-b, -a)


def support(slots, target, bounds):
    first, second = bounds
    (a, b), (c, d) = bounds
    polygon = [(a, c), (b, c), (b, d), (a, d)]
    domain = domain_rules(bounds)
    root = slots[target][1]
    checked = 0
    for s, t in product((1, -1), repeat=2):
        def neighbors(delta, sign, center):
            low, high = sorted(sign * x for x in delta)
            return [
                (i, box) for i, (_, value) in enumerate(slots) if i != target
                for box in signed(value)
                if center[0] + low <= box[1] and box[0] <= center[1] + high
            ]

        for (i, u), (j, v) in product(neighbors(first, s, root), neighbors(second, t, root)):
            if i == j:
                continue
            from_u = neighbors(second, t, u)
            from_v = set(neighbors(first, s, v))
            for k, w in from_u:
                if k in (i, j) or (k, w) not in from_v:
                    continue
                rules = square_rules((root, u, v, w), s, t)
                feasible = bool(clip(polygon, [(1, -1, 0), *rules]))
                assert feasible == independent_feasible([*domain, *rules])
                checked += 1
                if feasible:
                    return checked, [slots[l][0] for l in (i, j, k)]
    return checked, None


def audit(model, source, integers):
    assert len(integers) >= len(model["variables"])
    assert all(type(v) is int and 0 <= v <= m for v, m in zip(integers, model["upper"]))
    assert all(sum(integers[j] * a for j, a in terms) <= b for terms, b, _ in model["rows"])
    anchors = [(f"anchor {k}", tuple(sorted(source["orient"][k] * int(v) for v in pair)))
               for k, pair in source["ranges"].items()]
    S, = (val for label, val in anchors if label == "anchor 1")
    var_id = {name: i for i, name in enumerate(model["variables"])}
    slots = anchors + [(f"cell {i}", tuple(box[:2])) for i, box in enumerate(model["cells"])
                       if integers[var_id[f"cell[{i}] mass"]]]
    assert len(slots) == 32 and min(lo for _, (lo, _) in slots) > 0
    other = [pair for label, pair in slots if label != "anchor 1"]
    top = list(zip(*(sorted(endpoints, reverse=True)[:2] for endpoints in zip(*other))))
    bounds = [(max(0, S[0] - hi), S[1] - lo) for lo, hi in top]
    counts = Counter()
    unsupported = []
    for target, (name, _) in enumerate(slots):
        checked, witness = support(slots, target, bounds)
        counts[bool(witness)] += checked
        if witness is None:
            unsupported.append([name, checked])
    return {"top_magnitude_boxes": top, "delta_boxes": bounds, "unsupported": unsupported,
            "feasibility_checks": sum(counts.values())}


def controls():
    # The powers of two give every odd absolute magnitude through 63.
    powers = [(str(x), (x, x)) for x in range(1, 64, 2)]
    assert all(support(powers, i, [(2, 2), (4, 4)])[1] for i in range(32))
    # Two independent matchings cannot be chosen as commuting flips.
    offsets = (0, 2, 3, 4, 5, 6, 7, 8, 9, 11)
    filled = {base + k for base in (100, 500) for k in offsets}
    filled.update(base + k for base in (200, 300, 992) for k in (0, 3, 5, 8))
    assert len(filled) == 32 and sorted(filled)[-4:] == [992, 995, 997, 1000]
    for delta in (3, 5):
        # Each loop consumes an explicit pair at the appropriate difference.
        unmatched = set(filled)
        while unmatched:
            a = min(unmatched)
            unmatched.remove(a)
            unmatched.remove(a + delta)
    synthetic = [(str(x), (x, x)) for x in sorted(filled)]
    assert support(synthetic, 1, [(3, 3), (5, 5)])[1] is None
    assert synthetic[1][0] == "102"
    print("controls: all 32 powers-of-two slots supported; "
          "synthetic perfect matchings at both deltas leave slot 102 without a signed square")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prior", type=Path)
    parser.add_argument("--candidate", type=Path, action="append", default=[])
    args = parser.parse_args()
    controls()
    model_name, source_name = list(PINS)[:2]
    model = json.loads(pinned(args.prior / model_name, model_name))
    source = json.loads(pinned(args.prior / source_name, source_name))
    earlier = [
        ("single", HERE.parent / "shared-delta-support/checked/result.json"),
        ("matching", HERE.parent / "shared-delta-matching-cuts/candidate-after-cut-192.json"),
    ]
    runs = [(k, json.loads(pinned(path, k))["integers"]) for k, path in earlier]
    rounds = json.loads(gzip.decompress(pinned(HERE.parent / "shared-delta-multicut/rounds.json.gz", "rounds")))
    runs.extend((f"round {r['round']}", r["integer_candidate"]) for r in rounds["trials"][2:])
    for path in args.candidate:
        raw = path.read_bytes()
        name = f"{path.name} SHA-256 {hashlib.sha256(raw).hexdigest()}"
        runs.append((name, json.loads(raw)["integers"]))
    for name, integers in runs:
        print(json.dumps({"profile": name, **audit(model, source, integers)}, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
