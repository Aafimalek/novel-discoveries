#!/usr/bin/env python3
"""Independent checker for a pair-square archive.

Re-derives slot order and column offsets without pair-square.py, then checks
  * every square-support witness by a role-anchored enumeration of all signed
    squares through the witness slot (exact integer intervals, brute scan),
  * every first- and second-flip matching witness by translated signed boxes,
  * every no-good by an independent exact-cover search,
  * the second-flip structural rows against an independent rebuild.
"""
import argparse
import gzip
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path

from replay import INPUT, pinned

Z2_MAX = 262
Z1_MIN, GAP = 4, 4
Z3_LO, Z3_HI = 12, 402


def setup(prior):
    model, source = (json.loads(pinned(prior / name, digest)) for name, digest in INPUT)
    idx = {name: i for i, name in enumerate(model["variables"])}
    masses = [idx[f"cell[{i}] mass"] for i in range(len(model["cells"]))]
    zero = {row[0][0] for row, bound, _ in model["rows"] if len(row) == 1 and bound == 0 and row[0][1] > 0}
    cells = [(mass, tuple(cell[:2])) for mass, cell in zip(masses, model["cells"]) if mass not in zero]
    anchors = [(key, tuple(sorted(source["orient"][key] * int(x) for x in ends)))
               for key, ends in source["ranges"].items()]
    slots = cells + [(None, box) for _, box in anchors]
    central = len(cells) + [k for k, _ in anchors].index("1")
    center = dict(anchors)["1"]
    others = [box for key, box in anchors if key != "1"]
    lo, hi = [max(box[k] for box in others) for k in range(2)]
    tail = [box for _, box in cells if box[1] > hi]
    modes = [(lo, hi), *((max(lo, a), max(hi, b)) for a, b in tail)]
    atoms = sorted({d for a, b in modes for d in range(max(1, 2 * (center[0] - b)), 2 * (center[1] - a) + 1)})
    d_off = len(model["variables"]) + len(modes)
    e_off = d_off + len(atoms)
    dsel = {z: d_off + i for i, z in enumerate(atoms)}
    esel = {z: e_off + z - 1 for z in range(1, Z2_MAX + 1)}
    return slots, central, center, dsel, esel


def squares_through(slots, central, v, D1, D2):
    """All 4-sets of slots forming a signed square at doubled shifts (D1,D2) with v in it."""
    box = [(2 * a, 2 * b) for _, (a, b) in slots]
    shifts = (0, D1, D2, D1 + D2)
    found = set()
    for p in range(4):
        for sv in ((1,) if p == 0 else (1, -1)):
            a, b = box[v] if sv == 1 else (-box[v][1], -box[v][0])
            C = (a + shifts[p], b + shifts[p])          # interval for the corner value c
            used = [None] * 4
            used[p] = v
            signs = [None] * 4
            signs[p] = sv
            # Fill the remaining positions; 'used' holds None for open places.
            def run():
                def extend2(q, C, used, signs):
                    if q == 4:
                        if len(set(used)) != 4:
                            return
                        corner = used[0]
                        if corner == central:
                            if all(s == 1 for s in signs):
                                found.add(frozenset(used))
                        elif central not in used:
                            found.add(frozenset(used))
                        return
                    if q == p:
                        extend2(q + 1, C, used, signs)
                        return
                    for i in range(len(slots)):
                        if i in used:
                            continue
                        for s in ((1,) if q == 0 else (1, -1)):
                            lo, hi = box[i] if s == 1 else (-box[i][1], -box[i][0])
                            L, H = max(C[0], lo + shifts[q]), min(C[1], hi + shifts[q])
                            if L <= H:
                                u, g = list(used), list(signs)
                                u[q], g[q] = i, s
                                extend2(q + 1, (L, H), u, g)
                extend2(0, C, used, signs)
            run()
    return found


def control():
    """Positive control: a genuine six-weight family has a cover at its own pair."""
    from itertools import product as prod
    weights = [5, 6, 7, 9, 19, 38]
    values = sorted({abs(sum(w * s for w, s in zip(weights, signs))) for signs in prod((-1, 1), repeat=6)})
    assert len(values) == 32
    slots = [(i, (v, v)) for i, v in enumerate(values)]
    central = values.index(sum(weights))
    D1, D2 = 4 * weights[0], 4 * weights[1]
    sets = set()
    for v in range(32):
        found = squares_through(slots, central, v, D1, D2)
        assert found
        sets |= found
    assert cover_exists(sets, range(32))
    # A wrong pair must fail somewhere.
    assert not cover_exists({s for v in range(32) for s in squares_through(slots, central, v, D1 + 2, D2)}, range(32))


def compatible_graph(slots, z):
    E = [set() for _ in slots]
    for i, j in combinations(range(len(slots)), 2):
        (a, b), (c, d) = slots[i][1], slots[j][1]
        if any(2 * l <= z <= 2 * h for l, h in ((a - d, b - c), (c - b, d - a), (a + c, b + d))):
            E[i].add(j)
            E[j].add(i)
    return E


def check_matching(slots, w, selector, graphs):
    z = w["atom"]
    if z not in graphs:
        graphs[z] = compatible_graph(slots, z)
    E = graphs[z]
    groups = [set(g) for g in w["odd"]]
    assert groups and all(len(g) % 2 for g in groups)
    union = set().union(*groups)
    assert len(union) == sum(map(len, groups))
    assert all(E[v].isdisjoint(union - g) for g in groups for v in g)
    outside = set().union(*(E[v] for v in union)) - union
    coeff = {slots[v][0]: 1 for v in union if slots[v][0] is not None}
    coeff.update({slots[v][0]: -1 for v in outside if slots[v][0] is not None})
    coeff[selector[z]] = len(groups)
    rhs = sum(slots[v][0] is not None for v in union) + sum(slots[v][0] is None for v in outside)
    assert w["row"] == [[list(t) for t in sorted(coeff.items())], rhs]


def check_matching_multi(slots, w, selector, graphs):
    """A merged barrier row: the same odd groups and outside set at every listed atom."""
    groups = [set(g) for g in w["odd"]]
    assert groups and all(len(g) % 2 for g in groups)
    union = set().union(*groups)
    assert len(union) == sum(map(len, groups))
    rows = set()
    for z in w["atoms"]:
        if z not in graphs:
            graphs[z] = compatible_graph(slots, z)
        E = graphs[z]
        assert all(E[v].isdisjoint(union - g) for g in groups for v in g)
        outside = set().union(*(E[v] for v in union)) - union
        coeff = {slots[v][0]: 1 for v in union if slots[v][0] is not None}
        coeff.update({slots[v][0]: -1 for v in outside if slots[v][0] is not None})
        rhs = sum(slots[v][0] is not None for v in union) + sum(slots[v][0] is None for v in outside)
        rows.add(json.dumps([sorted(coeff.items()), rhs]))
    assert len(rows) == 1
    base, rhs = json.loads(rows.pop())
    coeff = dict(base)
    for z in w["atoms"]:
        coeff[selector[z]] = len(groups)
    assert w["row"] == [[list(t) for t in sorted((int(k), v) for k, v in coeff.items())], rhs]


def cover_exists(sets, universe):
    universe = frozenset(universe)
    sets = [s for s in sets if s <= universe]

    def go(rest):
        if not rest:
            return True
        v = min(rest)
        return any(go(rest - s) for s in sets if v in s and s <= rest)
    return go(universe)


def check_squares(witnesses, slots, central, anchors, dsel, esel, cache, anchors_only=False):
    n = 0
    for w in witnesses:
        z1, v, H = w["z1"], w["v"], set(w["H"])
        assert z1 in dsel and z1 >= Z1_MIN and v not in H and not (H & anchors)
        assert v in anchors or not anchors_only
        for z2 in w["z2"]:
            assert z1 + GAP <= z2 <= Z2_MAX
            key = (v, z1, z2)
            if key not in cache:
                cache[key] = squares_through(slots, central, v, z1, z2)
            assert all(sq & H for sq in cache[key]), (v, z1, z2)
            n += 1
        coeff = {dsel[z1]: 1}
        for z2 in w["z2"]:
            coeff[esel[z2]] = 1
        for u in H:
            coeff[slots[u][0]] = -1
        if v in anchors:
            rhs = 1
        else:
            coeff[slots[v][0]] = 1
            rhs = 2
        assert w["row"] == [[list(t) for t in sorted(coeff.items())], rhs]
    return n


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("prior", type=Path)
    p.add_argument("archive", type=Path)
    p.add_argument("--sha", required=True)
    p.add_argument("--compare", action="store_true", help="compare structural rows with pair-square.py")
    p.add_argument("--static", type=Path, help="static anchor-cut archive")
    p.add_argument("--static-sha")
    args = p.parse_args()
    blob = args.archive.read_bytes()
    assert sha256(blob).hexdigest() == args.sha, "archive SHA-256 mismatch"
    data = json.loads(gzip.decompress(blob))
    control()
    slots, central, center, dsel, esel = setup(args.prior)
    anchors = {i for i, (m, _) in enumerate(slots) if m is None}
    # 1. Square-support witnesses (solver loop and static anchor family).
    cache = {}
    nsq = check_squares(data["square_cuts"], slots, central, anchors, dsel, esel, cache)
    nstatic = 0
    if args.static:
        sblob = args.static.read_bytes()
        assert sha256(sblob).hexdigest() == args.static_sha, "static SHA-256 mismatch"
        nstatic = check_squares(json.loads(gzip.decompress(sblob))["anchor_cuts"], slots, central, anchors,
                                dsel, esel, cache, anchors_only=True)
    # 2. Matching witnesses.
    graphs = {}
    for w in data["d1_cuts"]:
        check_matching(slots, w, dsel, graphs)
    for w in data["d2_cuts"]:
        check_matching(slots, w, esel, graphs)
    third = data.get("options", {}).get("third", False)
    fsel = {}
    if third:
        base = max(esel.values()) + 1
        fsel = {z: base + i for i, z in enumerate(range(Z3_LO, Z3_HI + 1, 2))}
    for w in data.get("d3_cuts", []):
        assert all(Z3_LO <= z <= Z3_HI and z % 2 == 0 for z in w["atoms"])
        check_matching_multi(slots, w, fsel, graphs)
    # 3. No-goods.
    for w in data["nogoods"]:
        X = set(w["occupied"])
        assert anchors <= X and len(X) == 32
        sets = set()
        for v in X:
            sets |= {s for s in squares_through(slots, central, v, w["z1"], w["z2"]) if s <= X}
        assert not cover_exists(sets, X)
        occ = sorted(slots[i][0] for i in X - anchors)
        free = sorted(slots[i][0] for i in range(len(slots)) if i not in X)
        row = sorted([[j, 1] for j in occ] + [[j, -1] for j in free] +
                     [[dsel[w["z1"]], 1], [esel[w["z2"]], 1]])
        assert w["row"] == [row, len(occ) + 1]
    # 4. Second-flip structural rows, rebuilt independently.
    S0, S1 = center
    mine = [[sorted([j, 1] for j in esel.values()), 1], [sorted([j, -1] for j in esel.values()), -1],
            [sorted([[dsel[z], z] for z in dsel] + [[esel[z], -z] for z in esel]), -GAP]]
    mine += [[[[dsel[z], 1]], 0] for z in dsel if z < Z1_MIN]
    noncentral = [i for i in range(len(slots)) if i != central]
    for z in esel:
        high = [i for i in noncentral if 2 * slots[i][1][1] >= 2 * S0 - z]
        mine.append([sorted([[esel[z], 2]] + [[slots[i][0], -1] for i in high if i not in anchors]),
                     sum(i in anchors for i in high)])
        above = [i for i in noncentral if 2 * slots[i][1][0] > 2 * S1 - z]
        fixed = sum(i in anchors for i in above)
        free = [i for i in above if i not in anchors]
        K = len(free) + fixed - 1
        if K > 0:
            mine.append([sorted([[esel[z], K]] + [[slots[i][0], 1] for i in free]), 1 + K - fixed])
    if third:
        f = fsel
        mine += [[sorted([j, 1] for j in f.values()), 1], [sorted([j, -1] for j in f.values()), -1]]
        for z in f:
            high = [i for i in noncentral if 2 * slots[i][1][1] >= 2 * S0 - z]
            mine.append([sorted([[f[z], 3]] + [[slots[i][0], -1] for i in high if i not in anchors]),
                         sum(i in anchors for i in high)])
            above = [i for i in noncentral if 2 * slots[i][1][0] > 2 * S1 - z]
            fixed = sum(i in anchors for i in above)
            free = [i for i in above if i not in anchors]
            K = len(free) + fixed - 3
            if K > 0:
                mine.append([sorted([[f[z], K]] + [[slots[i][0], 1] for i in free]), 3 + K - fixed])
    if args.compare:
        import importlib.util
        spec = importlib.util.spec_from_file_location("pair_square", Path(__file__).with_name("pair-square.py"))
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        model = mod.Model(args.prior, static=False, third=third)
        assert sorted(json.dumps(r) for r in mine) == sorted(json.dumps(r[:2]) for r in model.new_rows)
        import random
        rng = random.Random(2026)
        sq = mod.Squares(model)
        for _ in range(40):
            z1 = rng.choice([z for z in dsel if z >= Z1_MIN])
            z2 = rng.randint(z1 + GAP, Z2_MAX)
            v = rng.randrange(len(slots))
            assert squares_through(slots, central, v, z1, z2) == set(sq.at(z1, z2).get(v, [])), (z1, z2, v)
    print(json.dumps({"control": "six-weight cover found; shifted pair rejected", "static_pair_checks": nstatic,
                      "d3_witnesses": len(data.get("d3_cuts", [])),
                      "square_witnesses": len(data["square_cuts"]), "square_pair_checks": nsq,
                      "d1_witnesses": len(data["d1_cuts"]), "d2_witnesses": len(data["d2_cuts"]),
                      "nogoods": len(data["nogoods"]), "trials": len(data["trials"]),
                      "structural_rows": len(mine)}))
    return mine


if __name__ == "__main__":
    main()
