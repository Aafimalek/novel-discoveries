#!/usr/bin/env python3
"""Stage Lean proofs that a normalized degree-one design satisfies every row of a solver core.

usage: stage-degone.py TAG PINS ORIGINAL.cnf CORE.cnf OUTDIR [--max-rows N] [--max-weight W]

TAG is the Lean tag (e.g. `D114`), PINS the `degone.py --pins` spec.  ORIGINAL
must be byte-identical to `degone.py ORIGINAL --pins PINS` (regenerated here and
compared).  CORE is the formula given to the kernel replay (`rup_core`): every
row must be a row of ORIGINAL up to literal order.

Every core row gets the recipe (block, parameters) of an original row with the
same literal set; the band modules prove membership of each core row in
`degOneCNF [[l₁], …]` by `DegreeOne.Mem.*` lemmas with `rfl`/`decide` side
conditions, and `satLeaf`/`satRawLeaf` transport it to `Sat.Fmla`.
"""
import argparse
import hashlib
import json
import sys
import tempfile
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import degone  # noqa: E402

CP = degone.CP


def read_dimacs(path):
    header, clauses, pending = None, [], []
    for line in Path(path).read_text().splitlines():
        f = line.split()
        if not f or f[0] == "c":
            continue
        if f[0] == "p":
            header = (int(f[2]), int(f[3]))
            continue
        for t in f:
            x = int(t)
            if x == 0:
                clauses.append(tuple(pending)); pending = []
            else:
                pending.append(x)
    assert not pending and header and len(clauses) == header[1]
    return header, clauses


def lean_list(xs): return "[" + ", ".join(map(str, xs)) + "]"


def pins_term(spec):
    """The case block as a Lean list of unit rows, e.g. `[[9733], [-9741]]`."""
    return "[" + ", ".join(lean_list(r) for r in degone.parse_pins(spec)) + "]"


def witness(name, params, j, P, row):
    imp = f"(pins := {P})"
    c = f"(c := {lean_list(row)})"
    if name == "saturation":
        return f"Mem.saturation {imp} {c} {params[0]} (by decide) rfl"
    if name == "support":
        p = params[0]
        r_ = f"(row := {lean_list(row)})"
        if j == 0:
            return f"Mem.supportBack {imp} {r_} {p} rfl"
        if j <= 36:
            return f"Mem.supportForward {imp} {r_} {p} {j - 1} (by decide) rfl"
        r, kind = divmod(j - 37, 3)
        if not (0 <= r <= 34) or (r == 34 and kind == 2):
            raise ValueError(f"unexpected support-block index {j}")
        lemma = ("Start", "Carry", "Stop")[kind] if r < 34 else ("Start", "Stop")[kind]
        return f"Mem.support{lemma} {imp} {r_} {p} {r} (by decide) rfl"
    if name in ("projectionLo", "projectionHi"):
        return f"Mem.{name} {imp} {c} {params[0]} {j} (by decide) rfl"
    if name in ("excessLo", "excessHi"):
        return f"Mem.{name} {imp} {c} {params[0]} {params[1]} {j} (by decide) rfl"
    if name == "anchor":
        return f"Mem.anchor {imp} {c} rfl"
    if name == "degreeRow":
        g, a, bits = params
        return f"Mem.degreeRow {imp} {c} {g} {a} {bits} {j} (by decide) rfl"
    if name == "degreeUnit":
        g, a = params
        return f"Mem.degreeUnit {imp} {c} {g} {a} rfl"
    if name == "leavesUsed":
        cpi, a, b = params
        i, jj = CP[cpi]
        return f"Mem.leavesUsed {imp} {c} {i} {jj} (by decide) {a} {b} rfl"
    if name == "freeOrder":
        g, a, d = params
        return f"Mem.freeOrder {imp} {c} {g} {a} {a + 1} {d} (by decide) (by decide) rfl"
    if name == "partnerOrder":
        g, d = params
        return f"Mem.partnerOrder {imp} {c} {g} {g + 1} {d} (by decide) (by decide) rfl"
    if name == "leafPartner":
        g, a = params
        return f"Mem.leafPartner {imp} {c} {g} {a} (by decide) (by decide) rfl"
    if name == "groupZeroUnique":
        g, a = params
        return f"Mem.groupZero {imp} {c} {g} {a} (by decide) (by decide) rfl"
    if name == "rectPlain":
        cpi, o, a, b, cc, n = params
        i, jj = CP[cpi]
        return f"Mem.rectPlain {imp} {c} {i} {jj} (by decide) {o} {n} {a} {b} {cc} rfl"
    if name == "rectShared":
        cpi, o, a, b, cc, n, t = params
        i, jj = CP[cpi]
        return f"Mem.rectShared {imp} {c} {i} {jj} (by decide) {o} {n} {a} {b} {cc} {t} rfl"
    if name == "lex":
        g, a, k, bs, d = params
        return (f"Mem.lex {imp} {c} {g} {a} {a + 1} {k} {bs} {d} (by decide) (by decide) "
                f"(by decide) rfl")
    if name == "extraDegree":
        k, a_, t, d = params
        return f"Mem.extraDegree {imp} {c} {k} {a_} {t} (by decide) {d} (by decide) rfl"
    if name == "pins":
        return f"Mem.pin {imp} {c} {j} rfl"
    raise ValueError(name)


PREFERENCE = ["pins", "anchor", "degreeUnit", "leafPartner", "groupZeroUnique", "leavesUsed",
              "freeOrder", "partnerOrder", "saturation", "degreeRow", "extraDegree", "projectionLo", "projectionHi",
              "excessLo", "excessHi", "rectPlain", "rectShared", "lex", "support"]


def balanced(lo, hi, leaf, join):
    if hi == lo + 1: return leaf(lo)
    mid = (lo + hi) // 2
    return join(balanced(lo, mid, leaf, join), balanced(mid, hi, leaf, join))


def sat_clause(row):
    expr = "Sat.Clause.nil"
    for lit in reversed(row):
        expr = f"Sat.Clause.cons (Sat.Literal.{'pos' if lit > 0 else 'neg'} {abs(lit) - 1}) ({expr})"
    return expr


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("tag")
    ap.add_argument("pins")
    ap.add_argument("original", type=Path)
    ap.add_argument("core", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("--max-rows", type=int, default=1024)
    ap.add_argument("--max-weight", type=int, default=4000)
    a = ap.parse_args()
    R = degone.recipes(degone.parse_pins(a.pins))
    with tempfile.TemporaryDirectory() as d:
        regen = Path(d) / "regen.cnf"
        degone.write_dimacs(regen, [r[3] for r in R])
        if regen.read_bytes() != a.original.read_bytes():
            raise SystemExit("ORIGINAL is not the degone.py output for these pins")
    _, original = read_dimacs(a.original)
    print(f"{a.tag}: original {len(original)} rows, sha256 "
          f"{hashlib.sha256(a.original.read_bytes()).hexdigest()}")
    best = {}
    for rec in R:
        key = tuple(sorted(rec[3]))
        old = best.get(key)
        if old is None or PREFERENCE.index(rec[0]) < PREFERENCE.index(old[0]):
            best[key] = rec
    _, core = read_dimacs(a.core)
    plan = []
    for n, row in enumerate(core):
        rec = best.get(tuple(sorted(row)))
        if rec is None:
            raise SystemExit(f"core row {n + 1} is not an original row: {row}")
        plan.append((list(row), rec[0], list(rec[1]), rec[2], list(rec[3])))
    out = a.out.resolve(); out.mkdir(parents=True, exist_ok=True)
    (out / "plan.json").write_text(json.dumps(plan) + "\n", newline="\n")
    print(f"{a.tag}: {len(plan)} core rows; " + str(dict(Counter(p[1] for p in plan))))

    tag, P = a.tag, pins_term(a.pins)
    model = f"degOneCNF {P}"
    ns = f"LatinGap.PairEncoding.DegreeOne.{tag}Linked"
    pre = f"""namespace {ns}
open LatinGap LatinGap.PairEncoding LatinGap.PairEncoding.DegreeOne LatinGap.PairEncoding.Families.Transport
set_option maxRecDepth 18000
set_option maxHeartbeats 0

"""
    common = f"(v : Nat → Bool) (modeled : ∀ c ∈ {model}, NumberedHolds v c)"
    members, ranges = [], []

    def leaf_f(i): return f"Sat.Fmla.one ({sat_clause(plan[i][0])})"
    def leaf_p(i):
        raw, name, params, j, ordered = plan[i]
        mem = "(" + witness(name, params, j, P, ordered) + ")"
        if raw == ordered:
            return f"satLeaf modeled {mem}"
        return f"satRawLeaf (raw := {lean_list(raw)}) modeled {mem} rfl"
    jf = lambda l, r: f"Sat.Fmla.and ({l}) ({r})"
    jp = lambda l, r: f"satAnd ({l}) ({r})"

    def part(lo, hi):
        weight = sum(len(p[0]) + (len(p[4]) if p[0] != p[4] else 0) for p in plan[lo:hi])
        if hi - lo <= a.max_rows and (weight <= a.max_weight or hi - lo == 1):
            n = len(members); mod = f"{tag}GeometryBand{n:02d}"; members.append(mod)
            ranges.append((lo, hi))
            src = (f"import DegOneBlocks\n\n{pre}"
                   f"def band{n:02d} : Sat.Fmla :=\n  {balanced(lo, hi, leaf_f, jf)}\n\n"
                   f"theorem satBand{n:02d} {common} :\n    (dimacsSatValuation v).satisfies_fmla band{n:02d} :=\n"
                   f"  {balanced(lo, hi, leaf_p, jp)}\n\nend {ns}\n")
            (out / f"{mod}.lean").write_text(src, encoding="utf-8", newline="\n")
            return f"band{n:02d}", f"satBand{n:02d} v modeled"
        mid = (lo + hi) // 2
        l, lp = part(lo, mid); r, rp = part(mid, hi)
        return jf(l, r), jp(lp, rp)

    formula, proof = part(0, len(plan))
    imports = "".join(f"import {m}\n" for m in members)
    root = f"Euler.Families.{tag}.core"  # scope used by replay-family.py
    band_of = {r: i for i, r in enumerate(ranges)}

    def match(lo, hi):
        if (lo, hi) in band_of:
            n = band_of[(lo, hi)]
            return f"band{n:02d}", f"band{n:02d}_eq"
        mid = (lo + hi) // 2
        lf, lpf = match(lo, mid); rf, rpf = match(mid, hi)
        geo = f"Sat.Fmla.and ({lf}) ({rf})"
        return geo, f"(congrArg₂ Sat.Fmla.and ({lpf}) ({rpf}) : {geo} = {tag}CoreNode% {lo} {hi})"

    top, top_proof = match(0, len(plan))
    assert top == formula
    eqs = "".join(f"theorem band{i:02d}_eq : band{i:02d} = {tag}CoreNode% {lo} {hi} := by\n  rfl\n\n"
                  for i, (lo, hi) in enumerate(ranges))
    (out / f"{tag}CoreMatch.lean").write_text(f"""import {tag}GeometryCore
import {tag}ProofCore

open Lean Elab Term in
/-- The constant `{root}.formula.lo.hi` defined by `rup_core` (numeric name components). -/
elab "{tag}CoreNode% " lo:num hi:num : term =>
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

{pre}/-- No valuation satisfies the degree-one case formula `{a.pins}`. -/
theorem noModel : ¬ ∃ v : Nat → Bool, ∀ c ∈ {model}, NumberedHolds v c := by
  apply noModel_of_core
  rw [exactRawCore]
  exact {root.rsplit('.', 1)[0]}.coreUnsat

#print axioms noModel
end {ns}
""", encoding="utf-8", newline="\n")
    order = members + [f"{tag}GeometryCore"]
    (out / "geometry-build-order.txt").write_text("".join(f"{m}\n" for m in order), newline="\n")
    print(f"{a.tag}: {len(members)} band modules")


if __name__ == "__main__":
    main()
