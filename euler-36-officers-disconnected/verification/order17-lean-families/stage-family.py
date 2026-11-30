#!/usr/bin/env python3
"""Stage Lean proofs that a size-17 family design satisfies every row of a solver core.

usage: stage-family.py CASE ORIGINAL.cnf CORE.cnf OUTDIR [--max-rows N] [--max-weight W]

CASE is `zero` or `q2`.  ORIGINAL is the exact `min2_f17.py CASE` DIMACS file
(hash-pinned).  CORE is the formula given to the kernel replay (`rup_core`):
every row must be a row of ORIGINAL up to literal order.

The script assigns a recipe (block and parameters) to every original row by
mirroring the generator's loop structure, independently recomputes every
recipe's clause from the DIMACS numbering and checks it against ORIGINAL, then
emits Lean band modules whose leaves prove membership of each core row in
`familyCNF` by an exact kernel computation (`rfl`).
"""
import argparse
import hashlib
import json
from itertools import combinations, product
from pathlib import Path

CASES = {
    "zero": dict(sha="13b12a92c17b98960b714e6d8ec91396dc01b58f8eaaf10b675f0163709f86fc",
                 words=((1, 2, 2, 2), (2, 2, 3, 3)), left=(4, 5), right=(4, 5), lexfix3=None,
                 tag="Zero", module="ZeroGeometry", lean=("zeroCodes", "zeroPins", ".zero", "zeroStarts"),
                 cnf="zeroCNF"),
    "q2": dict(sha="4ebe184cc5a21e89c218a0a32c55594711af66c9f9c6ab942fdbb90bdb058275",
               words=((1, 2, 0, 2), (2, 2, 1, 3)), left=(2, 3, 4, 5), right=(4, 5), lexfix3=6,
               tag="Q2", module="Q2Geometry", lean=("q2Codes", "q2Pins", ".q2", "q2LexStarts"),
               cnf="q2CNF"),
}
CP = list(combinations(range(4), 2))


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


# ---------------------------------------------------------------- numbering
def wordNum(w): return 1 + sum(a * 6 ** (3 - g) for g, a in enumerate(w))
def pNum(i, j, a, b):
    if i > j: i, j, a, b = j, i, b, a
    return 1297 + 36 * CP.index((i, j)) + 6 * a + b
def dNum(g, a, d): return 9719 + 7 * (6 * g + a) + d
def adj(g, a, b): return pNum(g, 1 if g == 0 else 0, a, b)


def ctrRow(m, k, base, idx, sign, r):
    l = lambda i: (-1 if sign else 1) * idx(i)
    s = lambda r, j, pos: (1 if pos else -1) * (base + (2 * j + r if r < 2 else k * r + j))
    out = [[l(r), s(r, 0, True)]]
    for j in range(k):
        if r + 1 < m: out += [[s(r, j, False), s(r + 1, j, True)]]
        if j + 1 < k: out += [[l(r + j + 1), s(r, j, False), s(r, j + 1, True)]]
        else: out += [[l(r + k), s(r, j, False)]]
    return out


def support(p):
    i, j = CP[p // 36]
    a, b = (p // 6) % 6, p % 6
    free = [g for g in range(4) if g not in (i, j)]
    def w(t):
        x = [0] * 4
        x[i] = a; x[j] = b; x[free[0]] = t // 6; x[free[1]] = t % 6
        return wordNum(x)
    pair = 1297 + p
    return ([[-pair] + [w(t) for t in range(36)]] + [[-w(t), pair] for t in range(36)]
            + [c for r in range(35) for c in ctrRow(35, 1, 1513 + 35 * p, w, True, r)])


def candidate(i):
    w = [i // 6 ** (3 - g) % 6 for g in range(4)]
    return [pNum(a, b, w[a], w[b]) for a, b in CP]


def deg(g, a, i):
    pat = [(i >> (5 - j)) & 1 for j in range(6)]
    cs = [(-1 if z else 1) * adj(g, a, j) for j, z in enumerate(pat)]
    m = sum(pat)
    if (m == 2 if g == a == 0 else m >= 2):
        return [cs + [(1 if d <= m else -1) * dNum(g, a, d)] for d in range(2, 7)]
    return [cs]


def opposite(i, j, o):
    k, l = [g for g in range(4) if g not in (i, j)]
    return (k, l) if o == 0 else (l, k)


def rect_clause(cpi, o, a, b, c, t):
    i, j = CP[cpi]; h, k = opposite(i, j, o)
    return [pNum(i, j, a, b), pNum(i, h, a, c), pNum(j, h, b, c), dNum(i, a, 3), dNum(j, b, 3),
            -pNum(i, k, a, t), -pNum(j, k, b, t), dNum(h, c, 3)]


def overlap_tuples(case, o_lo):
    L = lambda a: ("L", a); R = lambda a: ("R", a)
    if case == "zero":
        return [[L(a)] for a in range(6)]
    if case == "q2":
        return [[L(a), L(b), R(c)] for a, b in combinations(range(6), 2) for c in range(6)]
    raise ValueError(case)


def overlap_clause(case, cpi, o, a, b, xi):
    i, j = CP[cpi]; h, k = opposite(i, j, o)
    out = [pNum(i, j, a, b), dNum(i, a, 3), dNum(j, b, 3)]
    for side, t in overlap_tuples(case, h < k)[xi]:
        g = h if side == "L" else k
        out += [-pNum(i, g, a, t), -pNum(j, g, b, t)]
    return out


def lex_clause(g, a, k, bs, d):
    b = a + 1
    return ([-dNum(g, a, d)] + ([dNum(g, b, d + 1)] if d < 6 else [])
            + [(1 if ((bs >> (k - 1 - i)) & 1) == 0 else -1) * adj(g, u, i) for u in (a, b) for i in range(k)]
            + [-adj(g, a, k), adj(g, b, k)])


def pins(cfg):
    words, left, right = cfg["words"], cfg["left"], cfg["right"]
    out = [[-dNum(1, 2, 3)], [-pNum(0, 1, 0, 2)]] + [[wordNum(w)] for w in words]
    out += [[pNum(2, 3, a, b)] for a, b in product(left, right)]
    out += [[dNum(2, a, len(right))] for a in left] + [[dNum(3, b, len(left))] for b in right]
    if cfg["lexfix3"] == 6:  # q2 extra order clauses
        out += [[-dNum(3, 4, d), dNum(3, 5, d)] for d in range(3, 7)]
    return out


# ---------------------------------------------------------------- recipes
def recipes_for(case, cfg):
    words = cfg["words"]
    prefix = [max([1] + [w[i] for w in words]) + 1 for i in range(4)]
    lexstart = list(prefix)
    if cfg["lexfix3"] is not None:
        lexstart[3] = cfg["lexfix3"]
    R = []
    def block(name, rows, *params):
        R.extend((name, params, j, rows[j]) for j in range(len(rows)))
    for i in range(1296): R.append(("saturation", (i,), 0, candidate(i)))
    for p in range(216): block("support", support(p), p)
    for r in range(17): block("projectionLo", ctrRow(17, 19, 9073, lambda u: 1297 + u, False, r), r)
    for r in range(19): block("projectionHi", ctrRow(19, 17, 9396, lambda u: 1297 + u, True, r), r)
    block("anchors", [[1], [wordNum((0, 1, 1, 1))]])
    for g, a in product(range(4), range(6)):
        for bits in range(64): block("degreeRow", deg(g, a, bits), g, a, bits)
        block("degreeUnit", [[dNum(g, a, 0)], [dNum(g, a, 1)]], g, a)
    dpairs = []
    for g in range(4):
        dpairs += [(g, l, l + 1) for l in range(max(1 if g == 0 else 2, prefix[g]), 5)]
        if g == 1: dpairs.append((1, 0, 1))
    for n, (g, a, b) in enumerate(dpairs):
        for t in range(4):
            R.append(("degreeOrder", (4 * n + t,), 0, [-dNum(g, a, t + 3), dNum(g, b, t + 3)]))
    for i in range(1296): R.append(("saturation", (i,), 0, candidate(i)))
    for g in range(4):
        idx = lambda u, g=g: dNum(g, (u // 4) % 6, 3 + u % 4)
        for r in range(5): block("excessLo", ctrRow(5, 19, 9887 + 190 * g, idx, False, r), g, r)
        for r in range(19): block("excessHi", ctrRow(19, 5, 9982 + 190 * g, idx, True, r), g, r)
    block("pins", pins(cfg))
    for cpi, o, a, b, c, t in product(range(6), range(2), range(6), range(6), range(6), range(6)):
        R.append(("rectangle", (cpi, o, a, b, c, t), 0, rect_clause(cpi, o, a, b, c, t)))
    for cpi, o, a, b in product(range(6), range(2), range(6), range(6)):
        n = len(overlap_tuples(case, None))
        for xi in range(n):
            R.append(("overlap", (cpi, o, a, b, xi), 0, overlap_clause(case, cpi, o, a, b, xi)))
    for g in range(4):
        for a in range(lexstart[g], 5):
            for k in range(6):
                for bs in range(2 ** k):
                    for d in range(2, 7):
                        R.append(("lex", (g, a, k, bs, d), 0, lex_clause(g, a, k, bs, d)))
    return R


def lean_list(xs): return "[" + ", ".join(map(str, xs)) + "]"


def sat_clause(row):
    expr = "Sat.Clause.nil"
    for lit in reversed(row):
        expr = f"Sat.Clause.cons (Sat.Literal.{'pos' if lit > 0 else 'neg'} {abs(lit) - 1}) ({expr})"
    return expr


def witness(name, params, j, names):
    codes, pins_, case, starts = names
    imp = f"(codes := {codes}) (pins := {pins_}) (case := {case}) (starts := {starts})"
    if name == "saturation":
        return f"Blocks.saturation {imp} {params[0]} (by decide) rfl"
    if name == "support":
        p = params[0]
        if j == 0:
            return f"SupportFast.backward {imp} {p} rfl"
        if j <= 36:
            return f"SupportFast.forward {imp} {p} {j - 1} (by decide) rfl"
        r, kind = divmod(j - 37, 3)
        if not (0 <= r <= 34) or (r == 34 and kind == 2):
            raise ValueError(f"unexpected support-block index {j}")
        lemma = ("start", "carry", "stop")[kind] if r < 34 else ("start", "stop")[kind]
        return f"SupportFast.{lemma} {imp} {p} {r} (by decide) rfl"
    if name in ("projectionLo", "projectionHi"):
        return f"Blocks.{name} {imp} {params[0]} {j} (by decide) rfl"
    if name in ("excessLo", "excessHi"):
        return f"Blocks.{name} {imp} {params[0]} {params[1]} {j} (by decide) rfl"
    if name == "anchors":
        return f"Blocks.anchors {imp} {j} rfl"
    if name == "degreeRow":
        g, a, bits = params
        return f"Blocks.degreeRow {imp} {g} {a} {bits} {j} (by decide) rfl"
    if name == "degreeUnit":
        g, a = params
        return f"Blocks.degreeUnit {imp} {g} {a} {j} rfl"
    if name == "degreeOrder":
        return f"Blocks.degreeOrder {imp} {params[0]} rfl"
    if name == "pins":
        return f"Blocks.pins_mem {imp} {j} rfl"
    if name == "rectangle":
        cpi, o, a, b, c, t = params
        i, jj = CP[cpi]
        return f"Blocks.rectangle {imp} {i} {jj} (by decide) {o} {a} {b} {c} {t} rfl"
    if name == "overlap":
        cpi, o, a, b, xi = params
        i, jj = CP[cpi]
        return f"Blocks.overlap {imp} {i} {jj} (by decide) {o} {xi} {a} {b} rfl"
    if name == "lex":
        g, a, k, bs, d = params
        return (f"Blocks.lex {imp} {g} {a} {a + 1} {k} {bs} {d} (by decide) (by decide) (by decide) rfl")
    raise ValueError(name)


PREFERENCE = ["pins", "anchors", "degreeUnit", "degreeOrder", "saturation", "degreeRow", "projectionLo",
              "projectionHi", "excessLo", "excessHi", "rectangle", "overlap", "lex", "support"]


def balanced(lo, hi, leaf, join):
    if hi == lo + 1: return leaf(lo)
    mid = (lo + hi) // 2
    return join(balanced(lo, mid, leaf, join), balanced(mid, hi, leaf, join))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("case", choices=CASES)
    ap.add_argument("original", type=Path)
    ap.add_argument("core", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("--max-rows", type=int, default=512)
    ap.add_argument("--max-weight", type=int, default=None,
                    help="also split a band at its midpoint while its literal count exceeds W")
    ap.add_argument("--terminal-module", default=None)
    a = ap.parse_args()
    cfg = CASES[a.case]
    if hashlib.sha256(a.original.read_bytes()).hexdigest() != cfg["sha"]:
        raise SystemExit("original CNF hash mismatch")
    _, original = read_dimacs(a.original)
    _, core = read_dimacs(a.core)
    R = recipes_for(a.case, cfg)
    if len(R) != len(original):
        raise SystemExit(f"recipes predict {len(R)} rows, original has {len(original)}")
    bad = [n for n, (rec, row) in enumerate(zip(R, original)) if tuple(rec[3]) != row]
    if bad:
        raise SystemExit(f"{len(bad)} recipe mismatches, first {bad[:5]}: {R[bad[0]][:3]} {original[bad[0]]}")
    print(f"{a.case}: all {len(original)} original rows reproduced by independent recipe arithmetic")
    best = {}
    for rec in R:
        key = tuple(sorted(rec[3]))
        old = best.get(key)
        if old is None or PREFERENCE.index(rec[0]) < PREFERENCE.index(old[0]):
            best[key] = rec
    plan = []
    for n, row in enumerate(core):
        rec = best.get(tuple(sorted(row)))
        if rec is None:
            raise SystemExit(f"core row {n + 1} is not an original row: {row}")
        plan.append((list(row), rec[0], list(rec[1]), rec[2], list(rec[3])))
    out = a.out.resolve(); out.mkdir(parents=True, exist_ok=True)
    (out / "plan.json").write_text(json.dumps(plan) + "\n", newline="\n")
    from collections import Counter
    print(f"{a.case}: {len(plan)} core rows; " + str(dict(Counter(p[1] for p in plan))))

    tag, names = cfg["tag"], cfg["lean"]
    model = f"familyCNF {names[0]} {names[1]} {names[2]} {names[3]}"
    ns = f"LatinGap.PairEncoding.Families.{tag}Linked"
    pre = f"""namespace {ns}
open LatinGap LatinGap.PairEncoding LatinGap.PairEncoding.Families Transport
set_option maxRecDepth 18000
set_option maxHeartbeats 0

"""
    common = f"(v : Nat → Bool) (modeled : ∀ c ∈ {model}, NumberedHolds v c)"
    members = []

    def leaf_f(i): return f"Sat.Fmla.one ({sat_clause(plan[i][0])})"
    def leaf_p(i):
        raw, name, params, j, ordered = plan[i]
        # Name the ordered row explicitly (as the C15-C17 generator does); a
        # type ascription alone leaves `satRawLeaf` leaves failing to elaborate.
        w = witness(name, params, j, names)
        marker = f"(starts := {names[3]})"
        key = "row" if w.startswith("SupportFast.") else "c"
        assert w.count(marker) == 1
        mem = "(" + w.replace(marker, f"{marker} ({key} := {lean_list(ordered)})") + ")"
        if raw == ordered:
            return f"satLeaf modeled {mem}"
        return f"satRawLeaf (raw := {lean_list(raw)}) modeled {mem} rfl"
    jf = lambda l, r: f"Sat.Fmla.and ({l}) ({r})"
    jp = lambda l, r: f"satAnd ({l}) ({r})"

    def part(lo, hi):
        weight = sum(len(p[0]) + (len(p[4]) if p[0] != p[4] else 0) for p in plan[lo:hi])
        if hi - lo <= a.max_rows and (a.max_weight is None or weight <= a.max_weight or hi - lo == 1):
            n = len(members); mod = f"{tag}GeometryBand{n:02d}"; members.append(mod)
            ranges.append((lo, hi))
            src = (f"import FamilyTransport\nimport FamilySupportFast\nimport {cfg['module']}\n\n{pre}"
                   f"def band{n:02d} : Sat.Fmla :=\n  {balanced(lo, hi, leaf_f, jf)}\n\n"
                   f"theorem satBand{n:02d} {common} :\n    (dimacsSatValuation v).satisfies_fmla band{n:02d} :=\n"
                   f"  {balanced(lo, hi, leaf_p, jp)}\n\nend {ns}\n")
            (out / f"{mod}.lean").write_text(src, encoding="utf-8", newline="\n")
            return f"band{n:02d}", f"satBand{n:02d} v modeled"
        mid = (lo + hi) // 2
        l, lp = part(lo, mid); r, rp = part(mid, hi)
        return jf(l, r), jp(lp, rp)

    ranges = []
    formula, proof = part(0, len(plan))
    imports = "".join(f"import {m}\n" for m in members)

    # Exact identification with the kernel replay's core formula.  `rup_core`
    # (FastRupDriver) defines one constant `core.formula.lo.hi` for every midpoint
    # range; one `rfl` per band and `congrArg₂ Sat.Fmla.and` along the same
    # midpoint tree, with every intermediate type spelled out, keeps each kernel
    # check local.  (A single `rfl` on the whole formula exhausts -M2450.)
    root = f"Euler.Families.{tag}.core"
    band_of = {r: i for i, r in enumerate(ranges)}

    def match(lo, hi):
        if (lo, hi) in band_of:
            n = band_of[(lo, hi)]
            return f"band{n:02d}", f"band{n:02d}_eq"
        mid = (lo + hi) // 2
        lf, lpf = match(lo, mid); rf, rpf = match(mid, hi)
        geo = f"Sat.Fmla.and ({lf}) ({rf})"
        return geo, f"(congrArg₂ Sat.Fmla.and ({lpf}) ({rpf}) : {geo} = coreNode% {lo} {hi})"

    top, top_proof = match(0, len(plan))
    assert top == formula
    eqs = "".join(f"theorem band{i:02d}_eq : band{i:02d} = coreNode% {lo} {hi} := by\n  rfl\n\n"
                  for i, (lo, hi) in enumerate(ranges))
    (out / f"{tag}CoreMatch.lean").write_text(f"""import {tag}GeometryCore
import {tag}ProofCore

open Lean Elab Term in
/-- The constant `{root}.formula.lo.hi` defined by `rup_core` (numeric name components). -/
elab "coreNode% " lo:num hi:num : term =>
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
    ¬ ∃ v : Nat → Bool, ∀ c ∈ {cfg['cnf']}, NumberedHolds v c := by
  rintro ⟨v, modeled⟩
  exact refuted _ (geometryModel_satisfiesCore v modeled)

#print axioms geometryModel_satisfiesCore
#print axioms noModel_of_core
end {ns}
""", encoding="utf-8", newline="\n")
    order = [f"{m}" for m in members] + [f"{tag}GeometryCore"]
    (out / "geometry-build-order.txt").write_text("".join(f"{m}\n" for m in order), newline="\n")
    print(f"{a.case}: {len(members)} band modules")


if __name__ == "__main__":
    main()
