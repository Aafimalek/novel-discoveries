#!/usr/bin/env python3
"""Stage Lean proofs that a normalized design satisfies every row of a strengthened core.

usage: stage-x.py CASE ORIGINAL.cnf STRENGTHENED.cnf CORE.cnf OUTDIR [--max-rows N] [--max-weight W]

CASE is `zero`, `one` or one of the nine two-groups names of `stage-two.py`.  ORIGINAL is
the hash-pinned corrected formula (`zeroCNF`, `oneCNF`, `highCNF δ`, `lowCNF δ ax`).
STRENGTHENED must be ORIGINAL followed by `extraDegreeRows` (checked row for row against
independent recipe arithmetic).  CORE is the formula given to the kernel replay: every row
must be a row of STRENGTHENED up to literal order.

Writes `<TAG>GeometryBand*`, `<TAG>GeometryCore`, `<TAG>CoreMatch`, `<TAG>Linked`
(`noNumberedModel : ¬ ∃ v, ∀ c ∈ withExtra F, NumberedHolds v c`) and
`geometry-build-order.txt`.  The replay modules (`<TAG>ProofCore`, ..., `<TAG>KernelTerminal`,
namespace `Euler.Families.<TAG>`) come from `../order17-lean-families/replay-family.py`.
"""
import argparse
import hashlib
import importlib.util
import json
from collections import Counter
from itertools import combinations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


sf = load("stage_family", HERE.parent / "order17-lean-families" / "stage-family.py")
st = load("stage_two", HERE.parent / "order17-lean-two-groups" / "stage-two.py")
pNum, dNum, CP = sf.pNum, sf.dNum, sf.CP

ONE_SHA = "64d28a8a15f4b6aab5d85e9c003bed14659127ad522b9f8155b5987cc9ac1b60"
ONE_CFG = dict(words=((1, 2, 0, 2), (2, 2, 2, 3)), left=(3, 4, 5), right=(4, 5), lexfix3=None)
ANCHOR = {(-dNum(1, 0, d), dNum(1, 1, d)) for d in range(3, 7)}

# --------------------------------------------------------------- extra rows (ExtraRows.lean)
EXTRA = [(0, 2), (0, 3), (1, 2), (1, 3), (2, 1), (2, 3), (3, 1), (3, 2)]


def extra_row(k, a, t, d):
    g, h = EXTRA[k]
    pat = [(t >> (5 - j)) & 1 for j in range(6)]
    return ([(-1 if z else 1) * pNum(g, h, a, j) for j, z in enumerate(pat)]
            + [(1 if d <= sum(pat) else -1) * dNum(g, a, d)])


def extra_recipes():
    return [("extra", (k, a, t, d), 0, extra_row(k, a, t, d))
            for k, a, t, d in product(range(8), range(6), range(64), range(1, 7))]


# --------------------------------------------------------------- single-overlap recipes
def one_overlap_clause(cpi, o, a, b, xi):
    """`overlapTuples .one`: 15 pairs on the left side, then (left < right only) 36 [L r, R u]."""
    i, j = CP[cpi]; h, k = sf.opposite(i, j, o)
    out = [pNum(i, j, a, b), dNum(i, a, 3), dNum(j, b, 3)]
    tuples = [[("L", r), ("L", t)] for r, t in combinations(range(6), 2)]
    if h < k:
        tuples += [[("L", r), ("R", u)] for r, u in product(range(6), repeat=2)]
    for side, t in tuples[xi]:
        g = h if side == "L" else k
        out += [-pNum(i, g, a, t), -pNum(j, g, b, t)]
    return out


def one_recipes():
    cfg = ONE_CFG
    words = cfg["words"]
    prefix = [max([1] + [w[i] for w in words]) + 1 for i in range(4)]
    R = []

    def block(name, rows, *params):
        R.extend((name, params, j, rows[j]) for j in range(len(rows)))
    for i in range(1296): R.append(("saturation", (i,), 0, sf.candidate(i)))
    for p in range(216): block("support", sf.support(p), p)
    for r in range(17): block("projectionLo", sf.ctrRow(17, 19, 9073, lambda u: 1297 + u, False, r), r)
    for r in range(19): block("projectionHi", sf.ctrRow(19, 17, 9396, lambda u: 1297 + u, True, r), r)
    block("anchors", [[1], [sf.wordNum((0, 1, 1, 1))]])
    for g, a in product(range(4), range(6)):
        for bits in range(64): block("degreeRow", sf.deg(g, a, bits), g, a, bits)
        block("degreeUnit", [[dNum(g, a, 0)], [dNum(g, a, 1)]], g, a)
    dpairs = []
    for g in range(4):
        dpairs += [(g, l, l + 1) for l in range(max(1 if g == 0 else 2, prefix[g]), 5)]
        if g == 1: dpairs.append((1, 0, 1))
    for n, (g, a, b) in enumerate(dpairs):
        for t in range(4):
            R.append(("degreeOrder", (4 * n + t,), 0, [-dNum(g, a, t + 3), dNum(g, b, t + 3)]))
    for i in range(1296): R.append(("saturation", (i,), 0, sf.candidate(i)))
    for g in range(4):
        idx = lambda u, g=g: dNum(g, (u // 4) % 6, 3 + u % 4)
        for r in range(5): block("excessLo", sf.ctrRow(5, 19, 9887 + 190 * g, idx, False, r), g, r)
        for r in range(19): block("excessHi", sf.ctrRow(19, 5, 9982 + 190 * g, idx, True, r), g, r)
    block("pins", sf.pins(cfg))
    for cpi, o, a, b, c, t in product(range(6), range(2), range(6), range(6), range(6), range(6)):
        R.append(("rectangle", (cpi, o, a, b, c, t), 0, sf.rect_clause(cpi, o, a, b, c, t)))
    for cpi, o, a, b in product(range(6), range(2), range(6), range(6)):
        i, j = CP[cpi]; h, k = sf.opposite(i, j, o)
        for xi in range(15 + (36 if h < k else 0)):
            R.append(("overlap", (cpi, o, a, b, xi), 0, one_overlap_clause(cpi, o, a, b, xi)))
    for g in range(4):
        for a in range(prefix[g], 5):
            for k in range(6):
                for bs in range(2 ** k):
                    for d in range(2, 7):
                        R.append(("lex", (g, a, k, bs, d), 0, sf.lex_clause(g, a, k, bs, d)))
    return [rec for rec in R if tuple(rec[3]) not in ANCHOR]


# --------------------------------------------------------------- cases
def family_member(name, params, j, ordered, names):
    """`ordered ∈ familyCNF codes pins case starts`, with the row named explicitly."""
    w = sf.witness(name, params, j, names)
    marker = f"(starts := {names[3]})"
    key = "row" if w.startswith("SupportFast.") else "c"
    assert w.count(marker) == 1
    return "(" + w.replace(marker, f"{marker} ({key} := {sf.lean_list(ordered)})") + ")"


def case_info(case):
    """(tag, base formula Lean term, sha, recipes, base-membership function)."""
    if case == "zero":
        names = ("zeroCodes", "zeroPins", ".zero", "zeroStarts")
        return ("XZero", "zeroCNF", sf.CASES["zero"]["sha"], sf.recipes_for("zero", sf.CASES["zero"]),
                lambda n, p, j, o: family_member(n, p, j, o, names))
    if case == "one":
        names = ("oneCodes", "onePins", ".one", "oneStarts")
        return ("XOne", "oneCNF", ONE_SHA, one_recipes(),
                lambda n, p, j, o: f"(mem_oneCNF {family_member(n, p, j, o, names)} rfl)")
    family, diag, axis, tag, sha = st.CASES[case]
    if family == "high":
        model, memlem = f"(highCNF .{diag})", f"mem_highCNF (δ := .{diag})"
    else:
        ax = ".zero" if axis == 0 else ".two"
        model, memlem = f"(lowCNF .{diag} {ax})", f"mem_lowCNF (δ := .{diag}) (ax := {ax})"
    return ("X" + tag[2:], model, sha, st.recipes_for(family, diag, axis),
            lambda n, p, j, o: f"({memlem} (c := {sf.lean_list(o)}) ({st.witness(n, p, j, family, diag)}) rfl)")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("case", choices=["zero", "one"] + list(st.CASES))
    ap.add_argument("original", type=Path)
    ap.add_argument("strengthened", type=Path)
    ap.add_argument("core", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("--max-rows", type=int, default=512)
    ap.add_argument("--max-weight", type=int, default=4000)
    a = ap.parse_args()
    tag, base, sha, R, member = case_info(a.case)
    if hashlib.sha256(a.original.read_bytes()).hexdigest() != sha:
        raise SystemExit("original CNF hash mismatch")
    _, original = sf.read_dimacs(a.original)
    if len(R) != len(original) or any(tuple(r[3]) != row for r, row in zip(R, original)):
        raise SystemExit("recipes do not reproduce the original formula")
    X = extra_recipes()
    _, strengthened = sf.read_dimacs(a.strengthened)
    if [tuple(r[3]) for r in R + X] != strengthened:
        raise SystemExit("strengthened formula is not ORIGINAL ++ extraDegreeRows")
    print(f"{a.case}: {len(original)} + {len(X)} rows reproduced by recipe arithmetic")
    best = {}
    for rec in R:
        best.setdefault(tuple(sorted(rec[3])), rec)
    pref = (st.PREFERENCE if a.case not in ("zero", "one") else sf.PREFERENCE)
    for rec in R:
        key = tuple(sorted(rec[3]))
        if pref.index(rec[0]) < pref.index(best[key][0]):
            best[key] = rec
    for rec in X:
        best.setdefault(tuple(sorted(rec[3])), rec)
    _, core = sf.read_dimacs(a.core)
    plan = []
    for n, row in enumerate(core):
        rec = best.get(tuple(sorted(row)))
        if rec is None:
            raise SystemExit(f"core row {n + 1} is not a strengthened row: {row}")
        plan.append((list(row), rec[0], list(rec[1]), rec[2], list(rec[3])))
    out = a.out.resolve(); out.mkdir(parents=True, exist_ok=True)
    (out / "plan.json").write_text(json.dumps(plan) + "\n", newline="\n")
    print(f"{a.case}: {len(plan)} core rows; " + str(dict(Counter(p[1] for p in plan))))

    model = f"withExtra {base}"
    ns = f"LatinGap.PairEncoding.Strengthen.{tag}Linked"
    pre = f"""namespace {ns}
open LatinGap LatinGap.PairEncoding LatinGap.PairEncoding.Families LatinGap.PairEncoding.Strengthen Transport
set_option maxRecDepth 18000
set_option maxHeartbeats 0

"""
    common = f"(v : Nat → Bool) (modeled : ∀ c ∈ {model}, NumberedHolds v c)"

    def mem(i):
        raw, name, params, j, ordered = plan[i]
        if name == "extra":
            k, a_, t, d = params
            inner = (f"(extraDegree_mem (c := {sf.lean_list(ordered)}) {k} {a_} {t} (by decide) {d} "
                     f"(by decide) rfl)")
            return f"(mem_withExtra_right (F := {base}) {inner})"
        return f"(mem_withExtra_left (F := {base}) {member(name, params, j, ordered)})"

    def leaf_f(i): return f"Sat.Fmla.one ({sf.sat_clause(plan[i][0])})"

    def leaf_p(i):
        raw, ordered = plan[i][0], plan[i][4]
        if raw == ordered:
            return f"satLeaf modeled {mem(i)}"
        return f"satRawLeaf (raw := {sf.lean_list(raw)}) modeled {mem(i)} rfl"
    jf = lambda l, r: f"Sat.Fmla.and ({l}) ({r})"
    jp = lambda l, r: f"satAnd ({l}) ({r})"
    members, ranges = [], []

    def part(lo, hi):
        weight = sum(len(p[0]) + (len(p[4]) if p[0] != p[4] else 0) for p in plan[lo:hi])
        if hi - lo <= a.max_rows and (weight <= a.max_weight or hi - lo == 1):
            n = len(members); mod = f"{tag}GeometryBand{n:02d}"; members.append(mod)
            ranges.append((lo, hi))
            src = (f"import FamilyTransport\nimport FamilySupportFast\nimport StrengthenGeometry\n\n{pre}"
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
    node = f"{tag}CoreNode%"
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
elab (name := {tag}CoreNodeElab) "{node} " lo:num hi:num : term =>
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

/-! `{model}` (corrected `{a.case}`, SHA-256 `{sha[:16]}…`, plus the all-group degree rows)
has no model: the geometry-side core formula equals the replayed core, which is refuted. -/

{pre}theorem noNumberedModel : ¬ ∃ v : Nat → Bool, ∀ c ∈ {model}, NumberedHolds v c := by
  apply noModel_of_core
  rw [exactRawCore]
  exact Euler.Families.{tag}.coreUnsat

#print axioms noNumberedModel
end {ns}
""", encoding="utf-8", newline="\n")
    (out / "geometry-build-order.txt").write_text("".join(f"{m}\n" for m in members + [f"{tag}GeometryCore"]),
                                                  newline="\n")
    print(f"{a.case}: tag {tag}, {len(members)} band modules")


if __name__ == "__main__":
    main()
