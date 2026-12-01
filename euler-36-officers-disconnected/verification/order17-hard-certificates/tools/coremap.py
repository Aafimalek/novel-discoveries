#!/usr/bin/env python3
"""coremap.py FULL.cnf CORE.cnf MAP -- for each clause of CORE (1-based, in file order) write the
1-based id of a clause of FULL with the same set of literals, one id per line, distinct core
clauses getting distinct ids.

Untrusted helper: cake_lpr re-checks the remapped proof against FULL.  Exits non-zero if some
core clause has no equal clause in FULL.
"""
import sys

def clauses(path):
    out = []
    with open(path) as f:
        for line in f:
            if line.startswith(('c', 'p')) or not line.strip():
                continue
            lits = [int(t) for t in line.split()]
            assert lits[-1] == 0, line
            out.append(lits[:-1])
    return out

full = clauses(sys.argv[1])
core = clauses(sys.argv[2])
exact, same = {}, {}
for i, c in enumerate(full, 1):
    exact.setdefault(tuple(c), []).append(i)
    same.setdefault(tuple(sorted(set(c))), []).append(i)
# The map must be injective: the proof may delete a core clause while an equal one is still
# in use.  Prefer an unused row with the same literal order, then an unused row with the same
# literal set.
used = set()
def pick(cands):
    return next((j for j in cands if j not in used), None)
verbatim = 0
with open(sys.argv[3], 'w') as out:
    for c in core:
        j = pick(exact.get(tuple(c), []))
        verbatim += j is not None
        if j is None:
            j = pick(same.get(tuple(sorted(set(c))), []))
        if j is None:
            sys.exit(f'MISSING core clause {c} (or more copies than in the full formula)')
        used.add(j)
        out.write(str(j) + chr(10))
print(f'full={len(full)} core={len(core)} mapped={len(core)} injective=yes verbatim={verbatim}')
