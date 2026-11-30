#!/usr/bin/env python3
"""Find local linear-extension certificates for the pinned primal failures."""
import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

from posets import bits, ups


def linear_extensions(down, remaining):
    if not remaining:
        yield ()
        return
    for label in bits(remaining):
        if down[label] & remaining:
            continue
        for suffix in linear_extensions(down, remaining ^ (1 << label)):
            yield (label, *suffix)


def gap_interval(order, below, above):
    lower, upper = 0, len(order)
    for gap, label in enumerate(order):
        if below & (1 << label):
            lower = gap + 1
        if above & (1 << label):
            upper = gap
            break
    return lower, upper


def reduced_margins(down, up, a, b):
    remaining = ((1 << len(down)) - 1) ^ (1 << a) ^ (1 << b)
    for order in linear_extensions(down, remaining):
        lo_a, hi_a = gap_interval(order, down[a], up[a])
        lo_b, hi_b = gap_interval(order, down[b], up[b])
        ab = sum(max(0, hi_b - max(i, lo_b) + 1) for i in range(lo_a, hi_a + 1))
        ba = sum(max(0, min(i, hi_b) - lo_b + 1) for i in range(lo_a, hi_a + 1))
        yield order, 2 * ba - ab


def chain_matches(down, a, b, up):
    if a == b or (down[a] | up[a]) & (1 << b) or down[a] & ~down[b]:
        return False
    branch = (up[b] | (1 << b)) & ~up[a]
    return all((down[z] | up[z] | (1 << z)) & branch == branch for z in bits(branch))


def find_witness(down, max_aux):
    up = ups(down)
    labels = set(range(len(down)))
    best = None
    for a in sorted(labels):
        for b in sorted(labels):
            if not chain_matches(down, a, b, up):
                continue
            margins = list(reduced_margins(down, up, a, b))
            if sum(margin for _, margin in margins) < 0:
                continue
            limit = max_aux if best is None else len(best["aux"]) - 1
            for size in range(limit + 1):
                found = False
                for aux in combinations(sorted(labels - {a, b}), size):
                    removed = set(aux)
                    blocks = Counter()
                    for order, margin in margins:
                        blocks[tuple(z for z in order if z not in removed)] += margin
                    minimum = min(blocks.values())
                    if minimum >= 0:
                        best = {"a": a, "b": b, "aux": list(aux),
                                "blocks": len(blocks), "min_margin": minimum}
                        found = True
                        break
                if found:
                    break
            if best is not None and not best["aux"]:
                return best
    return best


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--max-aux", default=3, type=int, choices=range(4))
    args = parser.parse_args()
    result = {}
    for n in (10, 11):
        source = Path(__file__).with_name(f"codex-census-{n}-failures.json")
        rows = json.loads(source.read_bytes())
        witnesses = [find_witness(row["dual"], args.max_aux) for row in rows]
        counts = Counter("open" if w is None else str(len(w["aux"])) for w in witnesses)
        print(f"n={n}: {json.dumps(dict(counts), sort_keys=True)}", flush=True)
        result[str(n)] = witnesses
    args.output.write_bytes((json.dumps(result, separators=(",", ":")) + "\n").encode("ascii"))


if __name__ == "__main__":
    main()
