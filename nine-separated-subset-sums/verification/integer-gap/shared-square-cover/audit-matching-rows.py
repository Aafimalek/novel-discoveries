#!/usr/bin/env python3
"""Independently reconstruct the 397 conditional matching-cut rows."""
import argparse
from functools import cache
import gzip
from itertools import combinations
import json
from pathlib import Path

from replay import INPUT, pinned


def signed_boxes(lo, hi):
    return ((2 * lo, 2 * hi), (-2 * hi, -2 * lo))


def compatible(first, second, shift):
    return any(max(a, c + shift) <= min(b, d + shift)
               for a, b in first for c, d in second)


def matching_rows(model, source, witnesses):
    indices = {name: i for i, name in enumerate(model["variables"])}
    masses = [indices[f"cell[{i}] mass"] for i in range(len(model["cells"]))]
    assert all(model["upper"][i] == 1 for i in masses)
    zero = {row[0][0] for row, bound, _ in model["rows"]
            if len(row) == 1 and bound == 0 and row[0][1] > 0}
    cells = [(mass, tuple(cell[:2])) for mass, cell in zip(masses, model["cells"]) if mass not in zero]
    anchors = {key: tuple(sorted(source["orient"][key] * int(x) for x in ends))
               for key, ends in source["ranges"].items()}
    center = anchors["1"]
    others = [box for key, box in anchors.items() if key != "1"]
    lo, hi = [max(box[k] for box in others) for k in range(2)]
    tail = [box for _, box in cells if box[1] > hi]
    modes = [(lo, hi), *((max(lo, a), max(hi, b)) for a, b in tail)]
    atoms = sorted({d for a, b in modes
                    for d in range(max(1, 2 * (center[0] - b)), 2 * (center[1] - a) + 1)})
    offset = len(model["variables"]) + len(modes)
    selector = {delta: offset + i for i, delta in enumerate(atoms)}
    slots = cells + [(None, box) for box in anchors.values()]
    boxes = [signed_boxes(*box) for _, box in slots]

    @cache
    def edges(shift):
        edges = [set() for _ in boxes]
        for i, j in combinations(range(len(boxes)), 2):
            if compatible(boxes[i], boxes[j], shift):
                edges[i].add(j)
                edges[j].add(i)
        return edges

    for witness in witnesses:
        groups = [set(g) for g in witness["odd"]]
        assert groups and all(len(g) % 2 == 1 for g in groups)
        union = set().union(*groups)
        assert len(union) == sum(map(len, groups))
        assert all(0 <= v < len(slots) for v in union)
        neighbors = edges(witness["atom"])
        assert all(neighbors[v].isdisjoint(union - g) for g in groups for v in g)
        outside = set().union(*(neighbors[v] for v in union)) - union
        selected = [slots[v][0] for v in union if slots[v][0] is not None]
        entering = [slots[v][0] for v in outside]
        coefficients = {i: 1 for i in selected}
        coefficients.update({i: -1 for i in entering if i is not None})
        coefficients[selector[witness["atom"]]] = len(groups)
        row = [list(pair) for pair in sorted(coefficients.items())]
        assert witness["row"] == [row, len(selected) + entering.count(None)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prior", type=Path)
    parser.add_argument("--after", choices=(368, 397), default=368, type=int)
    args = parser.parse_args()
    archive, digest, count = {
        368: ("rounds-after-368.json.gz", "041b610aede1cf7f2927078d1ed3da2bbee7916c0436fa2a6808797976e334b0", 397),
        397: ("rounds-after-397.json.gz", "a3e093bbc414e67ca2ac028bdc03cba5ef4b9cf5b3a97c9d3b84054c8322c4b6", 451),
    }[args.after]
    witnesses = json.loads(gzip.decompress(pinned(Path(__file__).with_name(archive), digest)))["cuts"]
    assert len(witnesses) == count
    model, source = (json.loads(pinned(args.prior / name, checksum)) for name, checksum in INPUT)
    matching_rows(model, source, witnesses)
    print(f"Independent signed-interval audit verified {len(witnesses)} matching rows.")


if __name__ == "__main__":
    main()
