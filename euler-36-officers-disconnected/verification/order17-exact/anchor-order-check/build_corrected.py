#!/usr/bin/env python3
"""Rebuild each two-groups formula exactly as its pinned generator does, confirm the
archived SHA-256, and write a corrected CNF without the four group-1 anchor-order rows
  -D[1,0][d] v D[1,1][d]   (d = 3..6),  i.e. freq(1,0) <= freq(1,1).
Those rows are justified only when the two words through x may be interchanged freely;
in the two-groups normalizations that interchange is already used to place the common
neighbour, exactly as in the single-overlap case.  Usage: build_corrected.py OUTDIR"""
import hashlib, json, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
OUT = Path(sys.argv[1]); OUT.mkdir(parents=True, exist_ok=True)

def dimacs(F):
    return ("p cnf %d %d\n" % (F.nv, len(F.clauses)) +
            "".join(" ".join(map(str, c)) + " 0\n" for c in F.clauses)).encode()

def run(src, argv, scope_fixup=None):
    code = src.read_text().split("\nF.to_file(", 1)[0]
    sys.path.insert(0, str(src.parent))
    for m in ("anchored_base", "base"):
        sys.modules.pop(m, None)
    saved = sys.argv; sys.argv = argv
    scope = {"__name__": "__main__", "__file__": str(src)}
    try:
        exec(compile(code, str(src), "exec"), scope)
    finally:
        sys.argv = saved; sys.path.pop(0)
    if scope_fixup: scope_fixup(scope)
    return scope

def low_profile(case, axis):
    src = HERE / "two-groups-low-profile/sources/min2_f17.py"
    s = run(src, [str(src), case, "unused.cnf"])
    F, D = s["F"], s["D"]
    from itertools import combinations
    if axis >= 2:
        for a in range(3): F.append([-D[axis, a][3]])
    else:
        for labels in combinations(range(6), 4): F.append([-D[axis, a][3] for a in labels])
    return F, D

results = []
for fam in ("two-groups-high-profile", "two-groups-low-profile"):
    for meta in json.loads((HERE / fam / "manifest.json").read_text()):
        case = meta["case"]
        if fam.endswith("high-profile"):
            src = HERE / fam / "sources" / meta["source"]
            s = run(src, [str(src), "17", str(meta.get("minimum", 1)), "cnf-only", *meta["arguments"]])
            F, D = s["F"], s["D"]
        else:
            F, D = low_profile(meta["diagram"], int(meta["low_group"]))
        data = dimacs(F)
        h = hashlib.sha256(data).hexdigest()
        assert h == meta["cnf_sha256"], (case, h, meta["cnf_sha256"])
        drop = {(-D[1, 0][d], D[1, 1][d]) for d in range(3, 7)}
        present = sum(tuple(c) in drop for c in F.clauses)
        kept = [c for c in F.clauses if tuple(c) not in drop]
        out = ("p cnf %d %d\n" % (F.nv, len(kept)) + "".join(" ".join(map(str, c)) + " 0\n" for c in kept)).encode()
        name = f"{fam.split('-')[2]}-{case}.noanchor.cnf"
        (OUT / name).write_bytes(out)
        r = {"family": fam, "case": case, "archived_sha256": h, "anchor_rows_present": present,
             "corrected": name, "corrected_sha256": hashlib.sha256(out).hexdigest(), "clauses": len(kept)}
        results.append(r); print(json.dumps(r), flush=True)
(OUT / "corrected-manifest.json").write_text(json.dumps(results, indent=1) + "\n")
