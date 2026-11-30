#!/usr/bin/env python3
"""Stage Lean proofs that a normalized two-groups design satisfies every row of a solver core.

usage: stage-two.py CASE CORRECTED.cnf CORE.cnf OUTDIR [--max-rows N] [--max-weight W]

CASE is one of the nine corrected two-groups formulas (see CASES).  CORRECTED is
the hash-pinned `*.noanchor.cnf` written by
`order17-exact/anchor-order-check/build_corrected.py`.  CORE is the formula given
to the kernel replay: every row must be a row of CORRECTED up to literal order.

The script assigns a recipe (block and parameters) to every corrected row by
mirroring the generators (`min2_f17.py` + `double_low.py`, or `double.py`),
recomputes each clause from the DIMACS numbering and checks the whole file row for
row, then emits Lean band modules whose leaves prove membership of each core row in
`lowCNF δ ax` / `highCNF δ` by kernel computation.  For the high profile the Lean
list orders the same rows differently (family body first, then the per-word and
counter rows); the per-row witnesses do not depend on the order.

Numbering, counter, support and lex helpers are imported from
`../order17-lean-families/stage-family.py`.
"""
import argparse
import hashlib
import importlib.util
import json
from itertools import combinations, product
from pathlib import Path

_spec = importlib.util.spec_from_file_location(
    "stage_family", Path(__file__).resolve().parent.parent / "order17-lean-families" / "stage-family.py")
sf = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(sf)
wordNum, pNum, dNum, ctrRow, CP = sf.wordNum, sf.pNum, sf.dNum, sf.ctrRow, sf.CP

DIAG = {"same": ((1, 2, 0, 2), (2, 2, 2, 0)),
        "cross1": ((1, 2, 0, 1), (2, 2, 2, 2)),
        "cross2": ((1, 2, 0, 2), (2, 2, 2, 1))}
CASES = {
    "high-double-same": ("high", "same", None, "TGHiSame",
                         "492031f5cc916144deae18f683ec73c2e4a72ad92b1e0c1aaed7ccbaee6cf5ae"),
    "high-double-cross1": ("high", "cross1", None, "TGHiCross1",
                           "b86e8f19ba632019aeca3e71f13a7817f71e9496b8156a24ef7fe379561983bd"),
    "high-double-cross2": ("high", "cross2", None, "TGHiCross2",
                           "7417b7cb55b3819595ebc615637ac5330d86b4ea12f99ddd8318a31af3d31668"),
    "low-double-same.0": ("low", "same", 0, "TGLoSame0",
                          "f1767fefbbc0394e254a1c5e846d2efa4ebc0f606f51d9b3a6d0a5ca8a54b708"),
    "low-double-cross1.0": ("low", "cross1", 0, "TGLoCross10",
                            "24300a7aa4f7e83b0e7a8c05ab14234911172150c9f629fabd7225b88e833139"),
    "low-double-cross2.0": ("low", "cross2", 0, "TGLoCross20",
                            "837db8a731ee2132f7aacf264fe2b133bc19d3365c39682d43420607ea6a8796"),
    "low-double-same.2": ("low", "same", 2, "TGLoSame2",
                          "c5a7f6ca35205a8f6e06015290bec2d1c57b7e676ca6c5d1955248ce390caed8"),
    "low-double-cross1.2": ("low", "cross1", 2, "TGLoCross12",
                            "2b51fdccfb7da7c1913d8a38c81cfe009cb266538e706082ffc46aac50d3f80f"),
    "low-double-cross2.2": ("low", "cross2", 2, "TGLoCross22",
                            "51b30d6a5c4a969365cc6245ef3ae709530cf42ca39f26b603a555e9c5eee29f"),
}
ANCHOR = {(-dNum(1, 0, d), dNum(1, 1, d)) for d in range(3, 7)}


def overlap_clause(cpi, o, a, b, xi):
    """`.double`: two common neighbours on the left side."""
    i, j = CP[cpi]; h, k = sf.opposite(i, j, o)
    r, t = list(combinations(range(6), 2))[xi]
    return [pNum(i, j, a, b), dNum(i, a, 3), dNum(j, b, 3),
            -pNum(i, h, a, r), -pNum(j, h, b, r), -pNum(i, h, a, t), -pNum(j, h, b, t)]


def word_pins(words):
    return [[-dNum(1, 2, 3)], [-pNum(0, 1, 0, 2)]] + [[wordNum(w)] for w in words]


def low_pins(words):
    top = (3, 4, 5)
    return (word_pins(words) + [[pNum(2, 3, a, b)] for a, b in product(top, top)]
            + [[dNum(2, a, 3)] for a in top] + [[dNum(3, b, 3)] for b in top])


def axis_rows(axis):
    if axis == 0:
        return [[-dNum(0, a, 3) for a in S] for S in combinations(range(6), 4)]
    return [[-dNum(2, a, 3)] for a in range(3)]


def high_word(i):
    w = [i // 6 ** (3 - g) % 6 for g in range(4)]
    return [-wordNum(w)] + [dNum(g, w[g], 2) for g in range(4)]


def recipes_for(family, diag, axis):
    words = DIAG[diag]
    R = []
    def block(name, rows, *params):
        R.extend((name, params, j, rows[j]) for j in range(len(rows)))
    for i in range(1296): R.append(("saturation", (i,), 0, sf.candidate(i)))
    for p in range(216): block("support", sf.support(p), p)
    for r in range(17): block("projectionLo", ctrRow(17, 19, 9073, lambda u: 1297 + u, False, r), r)
    for r in range(19): block("projectionHi", ctrRow(19, 17, 9396, lambda u: 1297 + u, True, r), r)
    block("anchors", [[1], [wordNum((0, 1, 1, 1))]])
    for g, a in product(range(4), range(6)):
        for bits in range(64): block("degreeRow", sf.deg(g, a, bits), g, a, bits)
        block("degreeUnit", [[dNum(g, a, 0)], [dNum(g, a, 1)]], g, a)
    dpairs = []
    for g in range(4):
        dpairs += [(g, l, l + 1) for l in range(3, 5)]
        if g == 1: dpairs.append((1, 0, 1))
    for n, (g, a, b) in enumerate(dpairs):
        for t in range(4):
            R.append(("degreeOrder", (4 * n + t,), 0, [-dNum(g, a, t + 3), dNum(g, b, t + 3)]))
    for i in range(1296):
        R.append(("saturation", (i,), 0, sf.candidate(i)))
        if family == "high":
            R.append(("highWord", (i,), 0, high_word(i)))
    for g in range(4):
        idx = lambda u, g=g: dNum(g, (u // 4) % 6, 3 + u % 4)
        for r in range(5): block("excessLo", ctrRow(5, 19, 9887 + 190 * g, idx, False, r), g, r)
        for r in range(19): block("excessHi", ctrRow(19, 5, 9982 + 190 * g, idx, True, r), g, r)
    if family == "high":
        for g in range(4):
            idx = lambda u, g=g: dNum(g, u % 6, 3)
            for r in range(4): block("highCount", ctrRow(4, 2, 10647 + 8 * g, idx, False, r), g, r)
    else:
        block("pins", low_pins(words))
    for cpi, o, a, b, c, t in product(range(6), range(2), range(6), range(6), range(6), range(6)):
        R.append(("rectangle", (cpi, o, a, b, c, t), 0, sf.rect_clause(cpi, o, a, b, c, t)))
    for cpi, o, a, b in product(range(6), range(2), range(6), range(6)):
        for xi in range(15):
            R.append(("overlap", (cpi, o, a, b, xi), 0, overlap_clause(cpi, o, a, b, xi)))
    for g in range(4):
        for a in range(3, 5):
            for k in range(6):
                for bs in range(2 ** k):
                    for d in range(2, 7):
                        R.append(("lex", (g, a, k, bs, d), 0, sf.lex_clause(g, a, k, bs, d)))
    if family == "high":
        block("pins", word_pins(words))
    else:
        block("axis", axis_rows(axis))
    return [rec for rec in R if tuple(rec[3]) not in ANCHOR]


def witness(name, params, j, family, diag):
    pins = f"(twoWordPins .{diag})" if family == "high" else f"(lowPins .{diag})"
    imp = f"(codes := Diag.{diag}.codes) (pins := {pins}) (case := .double) (starts := Diag.{diag}.starts)"
    if name == "highWord":
        return f"Or.inr (highWordMem {params[0]} (by decide) rfl)"
    if name == "highCount":
        g, r = params
        return f"Or.inr (highCountMem {g} {r} {j} (by decide) rfl)"
    if name == "axis":
        return f"Or.inr (axisMem {j} rfl)"
    w = sf.witness(name, params, j, ("_", "_", "_", "_"))
    w = w.replace("(codes := _) (pins := _) (case := _) (starts := _)", imp)
    assert imp in w, (name, w)
    return f"Or.inl ({w})"


PREFERENCE = ["pins", "anchors", "axis", "degreeUnit", "degreeOrder", "saturation", "highWord",
              "degreeRow", "projectionLo", "projectionHi", "excessLo", "excessHi", "highCount",
              "rectangle", "overlap", "lex", "support"]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("case", choices=CASES)
    ap.add_argument("corrected", type=Path)
    ap.add_argument("core", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("--max-rows", type=int, default=1024)
    ap.add_argument("--max-weight", type=int, default=None)
    ap.add_argument("--check-only", action="store_true")
    a = ap.parse_args()
    family, diag, axis, tag, sha = CASES[a.case]
    if hashlib.sha256(a.corrected.read_bytes()).hexdigest() != sha:
        raise SystemExit("corrected CNF hash mismatch")
    _, original = sf.read_dimacs(a.corrected)
    R = recipes_for(family, diag, axis)
    if len(R) != len(original):
        raise SystemExit(f"recipes predict {len(R)} rows, corrected file has {len(original)}")
    bad = [n for n, (rec, row) in enumerate(zip(R, original)) if tuple(rec[3]) != row]
    if bad:
        raise SystemExit(f"{len(bad)} recipe mismatches, first {bad[:5]}: {R[bad[0]][:3]} {original[bad[0]]}")
    print(f"{a.case}: all {len(original)} corrected rows reproduced by independent recipe arithmetic")
    if a.check_only:
        return
    best = {}
    for rec in R:
        key = tuple(sorted(rec[3]))
        old = best.get(key)
        if old is None or PREFERENCE.index(rec[0]) < PREFERENCE.index(old[0]):
            best[key] = rec
    _, core = sf.read_dimacs(a.core)
    plan = []
    for n, row in enumerate(core):
        rec = best.get(tuple(sorted(row)))
        if rec is None:
            raise SystemExit(f"core row {n + 1} is not a corrected row: {row}")
        plan.append((list(row), rec[0], list(rec[1]), rec[2], list(rec[3])))
    out = a.out.resolve(); out.mkdir(parents=True, exist_ok=True)
    (out / "plan.json").write_text(json.dumps(plan) + "\n", newline="\n")
    from collections import Counter
    print(f"{a.case}: {len(plan)} core rows; " + str(dict(Counter(p[1] for p in plan))))

    if family == "high":
        model, memlem = f"highCNF .{diag}", f"mem_highCNF (δ := .{diag})"
    else:
        ax = ".zero" if axis == 0 else ".two"
        model, memlem = f"lowCNF .{diag} {ax}", f"mem_lowCNF (δ := .{diag}) (ax := {ax})"
    ns = f"LatinGap.PairEncoding.Families.{tag}Linked"
    pre = f"""namespace {ns}
open LatinGap LatinGap.PairEncoding LatinGap.PairEncoding.Families Transport
set_option maxRecDepth 18000
set_option maxHeartbeats 0

"""
    common = f"(v : Nat → Bool) (modeled : ∀ c ∈ {model}, NumberedHolds v c)"
    members, ranges = [], []

    def leaf_f(i): return f"Sat.Fmla.one ({sf.sat_clause(plan[i][0])})"
    def leaf_p(i):
        raw, name, params, j, ordered = plan[i]
        mem = f"({memlem} (c := {sf.lean_list(ordered)}) ({witness(name, params, j, family, diag)}) rfl)"
        if raw == ordered:
            return f"satLeaf modeled {mem}"
        return f"satRawLeaf (raw := {sf.lean_list(raw)}) modeled {mem} rfl"
    jf = lambda l, r: f"Sat.Fmla.and ({l}) ({r})"
    jp = lambda l, r: f"satAnd ({l}) ({r})"

    def part(lo, hi):
        weight = sum(len(p[0]) + (len(p[4]) if p[0] != p[4] else 0) for p in plan[lo:hi])
        if hi - lo <= a.max_rows and (a.max_weight is None or weight <= a.max_weight or hi - lo == 1):
            n = len(members); mod = f"{tag}GeometryBand{n:02d}"; members.append(mod)
            ranges.append((lo, hi))
            src = (f"import FamilyTransport\nimport FamilySupportFast\nimport TwoGroupsCNF\n\n{pre}"
                   f"def band{n:02d} : Sat.Fmla :=\n  {sf.balanced(lo, hi, leaf_f, jf)}\n\n"
                   f"theorem satBand{n:02d} {common} :\n    (dimacsSatValuation v).satisfies_fmla band{n:02d} :=\n"
                   f"  {sf.balanced(lo, hi, leaf_p, jp)}\n\nend {ns}\n")
            (out / f"{mod}.lean").write_text(src, encoding="utf-8", newline="\n")
            return f"band{n:02d}", f"satBand{n:02d} v modeled"
        mid = (lo + hi) // 2
        l, lp = part(lo, mid); r, rp = part(mid, hi)
        return jf(l, r), jp(lp, rp)

    formula, proof = part(0, len(plan))
    imports = "".join(f"import {m}\n" for m in members)
    root = f"Euler.Families.{tag}.core"
    node = f"tgCoreNode{tag}%"
    band_of = {r: i for i, r in enumerate(ranges)}

    def match(lo, hi):
        if (lo, hi) in band_of:
            n = band_of[(lo, hi)]
            return f"band{n:02d}", f"band{n:02d}_eq"
        mid = (lo + hi) // 2
        lf, lpf = match(lo, mid); rf, rpf = match(mid, hi)
        geo = f"Sat.Fmla.and ({lf}) ({rf})"
        return geo, f"(congrArg₂ Sat.Fmla.and ({lpf}) ({rpf}) : {geo} = {node} {lo} {hi})"

    top, top_proof = match(0, len(plan))
    assert top == formula
    eqs = "".join(f"theorem band{i:02d}_eq : band{i:02d} = {node} {lo} {hi} := by\n  rfl\n\n"
                  for i, (lo, hi) in enumerate(ranges))
    (out / f"{tag}CoreMatch.lean").write_text(f"""import {tag}GeometryCore
import {tag}ProofCore

open Lean Elab Term in
/-- The constant `{root}.formula.lo.hi` defined by `rup_core` (numeric name components). -/
elab (name := tgCoreNode{tag}) "{node} " lo:num hi:num : term =>
  return mkConst (Name.num (Name.num (`{root} ++ `formula) lo.getNat) hi.getNat)

{pre}{eqs}theorem exactRawCore : coreFormula = {root}.cnf :=
  {top_proof}

#print axioms exactRawCore
end {ns}
""", encoding="utf-8", newline="\n")
    (out / f"{tag}GeometryCore.lean").write_text(f"""{imports}
{pre}def coreFormula : Sat.Fmla :=
  {formula}

theorem geometryModel_satisfiesCore {common} :
    (dimacsSatValuation v).satisfies_fmla coreFormula :=
  {proof}

theorem noModel_of_core (refuted : coreFormula.proof Sat.Clause.nil) :
    ¬ ∃ v : Nat → Bool, ∀ c ∈ {model}, NumberedHolds v c := by
  rintro ⟨v, modeled⟩
  exact refuted _ (geometryModel_satisfiesCore v modeled)

#print axioms geometryModel_satisfiesCore
#print axioms noModel_of_core
end {ns}
""", encoding="utf-8", newline="\n")
    (out / f"{tag}Linked.lean").write_text(f"""import {tag}CoreMatch
import {tag}KernelTerminal

/-! `{model}` (corrected `{a.case}`, SHA-256 `{sha[:16]}…`) has no model:
the geometry-side core formula equals the replayed core, which is refuted. -/

{pre}theorem noNumberedModel : ¬ ∃ v : Nat → Bool, ∀ c ∈ {model}, NumberedHolds v c := by
  apply noModel_of_core
  rw [exactRawCore]
  exact Euler.Families.{tag}.coreUnsat

#print axioms noNumberedModel
end {ns}
""", encoding="utf-8", newline="\n")
    order = members + [f"{tag}GeometryCore"]
    (out / "geometry-build-order.txt").write_text("".join(f"{m}\n" for m in order), newline="\n")
    print(f"{a.case}: {len(members)} band modules")


if __name__ == "__main__":
    main()
