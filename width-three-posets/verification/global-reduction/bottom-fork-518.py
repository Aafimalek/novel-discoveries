#!/usr/bin/env python3
"""Can a p <= 5/18 rule at the bottom fork repair the primal statement?

Reads the primal failures from a census-dual.py log (JSON lines with "down").
For each failure and each good pair with 3 c(a,b) <= 2 t (every one of them has
a fork directly above b), print exactly:
  * Pr(a<b) and whether 18 c <= 5 t (the threshold of the fork/diamond and
    layered theorems of the main note, e.g. balanced_of_layeredBranch,
    balanced_of_frontForkRankReach);
  * the branch S and whether it has the FrontForkShape of LayeredSecondDouble.lean
    (S = {b} + {x, y} + labels above both x and y).
A failure in which no weak pair has 18 c <= 5 t cannot be repaired by any rule
that certifies the bottom fork cut only when p <= 5/18.  The counts are
recomputed here by independent.py (explicit enumeration of linear extensions).

Usage: python bottom-fork-518.py CENSUS_LOG
"""
import json
import sys
from fractions import Fraction

import independent as ind


def main():
    unrepairable = 0
    total = 0
    for line in open(sys.argv[1]):
        r = json.loads(line)
        if "down" not in r:
            continue
        total += 1
        P = r["down"]
        n, lt = ind.decode(P)
        le = ind.check_order(n, lt)
        t, c = ind.counts(n, ind.extensions(n, lt))
        assert t == r["t"]
        rows = []
        low = False
        for a in range(n):
            for b in range(n):
                if a == b or le(b, a) or lt[a][b]:
                    continue
                if not all(lt[z][b] for z in range(n) if lt[z][a]):
                    continue
                if 3 * c[a][b] > 2 * t:
                    continue
                S = [z for z in range(n) if le(b, z) and not lt[a][z]]
                rest = [z for z in S if z != b]
                mins = [z for z in rest if not any(lt[w][z] for w in rest)]
                assert len(mins) == 2, (P, a, b)   # bottom fork
                x, y = mins
                front = all(lt[x][z] and lt[y][z] for z in rest if z not in (x, y))
                le518 = 18 * c[a][b] <= 5 * t
                low |= le518
                rows.append({"a": a, "b": b, "Pr": str(Fraction(c[a][b], t)),
                             "p_le_5/18": le518, "branch": S, "front_fork_shape": front})
        unrepairable += not low
        print(json.dumps({"down": P, "t": t, "some_weak_pair_p_le_5/18": low,
                          "weak_pairs": rows}), flush=True)
    print(json.dumps({"failures": total, "no_weak_pair_with_p_le_5/18": unrepairable}))


if __name__ == "__main__":
    main()
