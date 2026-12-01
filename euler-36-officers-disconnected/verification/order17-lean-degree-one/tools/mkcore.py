#!/usr/bin/env python3
"""mkcore.py ORIG.cnf TRIM.lrat CORE.cnf CORE.lrat
Core = original clauses referenced by the (lrat-trim) proof, in original order; renumber
original ids to 1..m, keep lemma ids, drop deletions of unused originals."""
import sys
orig, trim, core_out, lrat_out = sys.argv[1:5]
rows = []
for l in open(orig):
    if l.startswith(("c", "p")) or not l.strip(): continue
    rows.append(l.strip())
N = len(rows)
used = bytearray(N + 1)
with open(trim, "rb") as f:
    for l in f:
        x = l.split()
        if x[1] == b"d": continue
        z = x.index(b"0", 1)
        for h in x[z + 1:-1]:
            h = int(h)
            if h <= N: used[h] = 1
ids = [i for i in range(1, N + 1) if used[i]]
new = {i: k for k, i in enumerate(ids, 1)}
nv = max(abs(int(t)) for i in ids for t in rows[i - 1].split()[:-1])
with open(core_out, "w") as g:
    g.write(f"p cnf {nv} {len(ids)}\n")
    for i in ids: g.write(rows[i - 1] + "\n")
m = len(ids)
with open(trim, "rb") as f, open(lrat_out, "wb") as g:
    for l in f:
        x = l.split()
        if x[1] == b"d":
            ks = [int(t) for t in x[2:-1]]
            ks = [new[k] if k <= N else k for k in ks if k > N or k in new]
            if ks: g.write(x[0] + b" d " + b" ".join(str(k).encode() for k in ks) + b" 0\n")
            continue
        z = x.index(b"0", 1)
        hs = [int(t) for t in x[z + 1:-1]]
        hs = [new[h] if h <= N else h for h in hs]
        g.write(b" ".join(x[:z + 1]) + b" " + b" ".join(str(h).encode() for h in hs) + b" 0\n")
print(f"core {m} of {N} rows")
