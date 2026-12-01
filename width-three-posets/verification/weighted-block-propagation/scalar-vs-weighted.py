#!/usr/bin/env python3
"""Which cuts of the 77-cut whole-branch example pass the rail scalar condition?

Reads the order masks from WholeBranchExample.lean. For every rail cut that is
a branch ideal with two incomparable heads, it takes the largest exact anchor
credit min(|D(u)|,|D(v)|)+|D(u) ∪ D(v)| over u, v in the cut, C = |D|+1, the
gate counts A, B, and tests A*B <= (credit-C)*(A+B), the hypothesis of
exists_balanced_of_rail_scalar with the best slack. Untrusted computation.
"""
import re
from pathlib import Path

src = (Path(__file__).resolve().parent / "WholeBranchExample.lean").read_text(encoding="utf-8")
masks = eval(re.search(r"def masks : List Nat := (\[.*?\])", src).group(1))
lt = lambda u, v: (masks[v] >> u) & 1 == 1
le = lambda u, v: u == v or lt(u, v)
br = [z for z in range(25) if le(1, z) and not lt(0, z)]
X, Y = list(range(1, 14)), list(range(14, 25))
low = lambda u: {z for z in br if le(z, u)}
total, fails = 0, []
for I in range(len(X)):
    for J in range(len(Y)):
        x, y = X[I], Y[J]
        if le(x, y) or le(y, x):
            continue
        D = set(X[:I]) | set(Y[:J])
        if not all(z in D for w in D for z in br if le(z, w)):
            continue
        total += 1
        best = max(min(len(low(u)), len(low(v))) + len(low(u) | low(v)) for u in D for v in D)
        C = len(D) + 1
        A = len([z for z in Y[J:] if not lt(x, z)])
        B = len([z for z in X[I:] if not lt(y, z)])
        if not (best >= C and A * B <= (best - C) * (A + B)):
            fails.append((I, J, sorted(D), C, A, B, best))
print(f"{total} incomparable ideal cuts; {len(fails)} fail the rail scalar condition")
for I, J, D, C, A, B, best in fails:
    print(f"fails at I={I} J={J} D={D} C={C} A={A} B={B} best credit={best}: "
          f"A*B={A*B} > (credit-C)*(A+B)={(best-C)*(A+B)}")
