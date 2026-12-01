#!/usr/bin/env python3
"""Generate WholeBranchExample.lean: the 77-cut whole-branch example as a
concrete poset on Fin 25, with one certificate per proper rail cut.

Label encoding: 0 = a (isolated), 1 = b, 2 = p, 3+k = x_k, 14+k = y_k.
Certificates are found with exactly the static inequalities of
`SingleCertificate` / `WeightedCertificate` (see replay-cuts.py); the
Lean kernel re-checks every one of them, so this script is untrusted.
"""
from itertools import product
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
spec = spec_from_file_location("replay", HERE / "replay-cuts.py")
replay = module_from_spec(spec)
spec.loader.exec_module(replay)

labels, less = replay.build()
index = {"b": 1, "p": 2, **{f"x{k}": 3 + k for k in range(11)}, **{f"y{k}": 14 + k for k in range(11)}}
S = labels
lt = lambda u, v: (u, v) in less
le = lambda u, v: u == v or lt(u, v)
upper = {x: sum(1 for z in S if not lt(x, z)) for x in S}
lower = {u: frozenset(z for z in S if le(z, u)) for u in S}
gate = {(x, y): sum(1 for z in S if not lt(x, z) and not le(y, z)) for x in S for y in S}


def single(x, u, v):
    size = len(lower[u] | lower[v])
    return upper[x] <= min(len(lower[u]), len(lower[v])) + size


def weighted(x, y, u, v, p, q):
    size = len(lower[u] | lower[v])
    al, be = size - len(lower[u]), size - len(lower[v])
    if p + q == 0 or al + be == 0 or x == y:
        return False
    rhs = 2 * (p + q) * ((al + be) * size)
    ex = 2 * (p + q) * (al * be)
    return ((al + be) * (p * gate[x, y] + q * upper[y]) + ex <= rhs and
            (al + be) * (p * upper[x] + q * gate[y, x]) + ex <= rhs)


X = ["b", "p"] + [f"x{k}" for k in range(11)]
Y = [f"y{k}" for k in range(11)]
masks = [0] * 25
for (u, v) in less:
    masks[index[v]] |= 1 << index[u]

entries = []
for i in range(len(X) + 1):
    for j in range(len(Y) + 1):
        D = set(X[:i]) | set(Y[:j])
        if "b" not in D or len(D) == len(S):
            continue
        out = [z for z in S if z not in D]
        ins = sorted(D, key=index.get)
        cert = next((f".single {i} {j} {index[x]} {index[u]} {index[v]}"
                     for x in out for u in ins for v in ins if single(x, u, v)), None)
        if cert is None:
            for x, y in product(out, repeat=2):
                if x == y:
                    continue
                A, B = upper[x] - gate[x, y], upper[y] - gate[y, x]
                found = next((f".weighted {i} {j} {index[x]} {index[y]} {index[u]} {index[v]} {B} {A}"
                              for u in ins for v in ins if weighted(x, y, u, v, B, A)), None)
                if found:
                    cert = found
                    break
        if cert is None:
            sys.exit(f"no certificate at cut {(i, j)}")
        entries.append(cert)

table = ",\n  ".join(entries)
template = (HERE / "WholeBranchExample.lean.in").read_text(encoding="utf-8")
out = (template.replace("@MASKS@", ", ".join(map(str, masks)))
       .replace("@TABLE@", table))
(HERE / "WholeBranchExample.lean").write_bytes(out.encode("utf-8"))
print(f"{len(entries)} certificates, "
      f"{sum(e.startswith('.weighted') for e in entries)} weighted")
