#!/usr/bin/env python3
"""Stage bounded Lean coverage proofs for every ordered G510 solver clause."""

import argparse
from hashlib import sha256
from pathlib import Path


CORE_SHA = "402a62b9e2c4fabdecf8668d9df85f41c2011f2e3b17697cfa424d82ae8723e9"
VERTICES = 510
EDGES = 2504
COLORS = 4
FIXED = [(0, 0), (3, 1), (4, 2)]
ROWS = VERTICES + COLORS * EDGES + len(FIXED)

BASE = """import G510Edges
import ColourCNF
import G510ProofCore

namespace HN.G510

open Sat HN.ColourCNF

def edgesNat : List (Nat × Nat) := edges.map (fun e => (e.1.val, e.2.val))
def fixedCols : List (Nat × Nat) := [(0, 0), (3, 1), (4, 2)]

theorem triangle : ((0 : Fin 510), (3 : Fin 510)) ∈ edges ∧
    ((3 : Fin 510), (4 : Fin 510)) ∈ edges ∧
    ((0 : Fin 510), (4 : Fin 510)) ∈ edges := by
  decide +kernel

end HN.G510

namespace HN.G510.RawBridge

open Sat HN.ColourCNF

open Lean Elab Term in
elab "g510_raw " lo:num hi:num : term => do
  let name := Name.num (Name.num `HN.G510.core.formula lo.getNat) hi.getNat
  unless (← getEnv).contains name do
    throwError "missing generated core formula declaration {name}"
  pure (mkConst name)

def expected : Fmla := colourFmla 510 4 edgesNat fixedCols

private theorem singleton {c : Clause} (h : c ∈ expected) :
    expected.subsumes (Fmla.one c) :=
  ⟨fun _ hc => by
    rw [List.mem_singleton.mp hc]
    exact h⟩

theorem combine {left right : Fmla} (hl : expected.subsumes left) (hr : expected.subsumes right) :
    expected.subsumes (Fmla.and left right) :=
  ⟨fun c hc => (List.mem_append.mp hc).elim (hl.1 c) (hr.1 c)⟩

theorem vertexLeaf (u : Nat) (hu : u < 510) :
    expected.subsumes (Fmla.one (vertexClause 4 u)) :=
  singleton (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl
    (List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩)))))

theorem edgeLeaf (a b : Fin 510) (t : Nat) (he : (a, b) ∈ edges) (ht : t < 4) :
    expected.subsumes (Fmla.one [Literal.neg (a.val * 4 + t), Literal.neg (b.val * 4 + t)]) :=
  singleton (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
    (List.mem_flatMap.mpr ⟨(a.val, b.val), List.mem_map.mpr ⟨(a,b), he, rfl⟩,
      List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩⟩)))))

theorem fixedLeaf (u t : Nat) (hu : (u, t) ∈ fixedCols) :
    expected.subsumes (Fmla.one (unitClause 4 (u, t))) :=
  singleton (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨(u,t), hu, rfl⟩)))

"""


def shard_membership(shard):
    name = f"edges{shard:02d}"
    disjunction = "true_or" if shard == 0 else "or_true" if shard == 10 else "true_or, or_true"
    return f"""theorem {name}_at (i : Nat) (a b : Fin 510) (h : {name}[i]? = some (a, b)) :
    (a, b) ∈ edges := by
  have he : (a, b) ∈ {name} := List.mem_iff_getElem?.mpr ⟨i, h⟩
  simp only [edges, List.mem_append, he, {disjunction}]

"""


def validate(core):
    data = core.read_bytes()
    if sha256(data).hexdigest() != CORE_SHA:
        raise ValueError("unexpected G510 core")
    header, *lines = data.splitlines()
    if header.split() != [b"p", b"cnf", b"2040", str(ROWS).encode()] or len(lines) != ROWS:
        raise ValueError("unexpected dimensions")
    rows = [list(map(int, line.split())) for line in lines]
    for u, row in enumerate(rows[:VERTICES]):
        if row != [u * COLORS + t + 1 for t in range(COLORS)] + [0]:
            raise ValueError(f"vertex row {u} differs")
    pairs = []
    for index in range(EDGES):
        start = VERTICES + index * COLORS
        x, y, _ = rows[start]
        u, v = (-x - 1) // COLORS, (-y - 1) // COLORS
        target = [[-(u * COLORS + t + 1), -(v * COLORS + t + 1), 0] for t in range(COLORS)]
        if not (0 <= u < VERTICES and 0 <= v < VERTICES) or rows[start:start + COLORS] != target:
            raise ValueError(f"edge rows for pair {index} differ")
        pairs.append((u, v))
    if rows[-len(FIXED):] != [[u * COLORS + t + 1, 0] for u, t in FIXED]:
        raise ValueError("fixed-colour rows differ")
    return pairs


def stage(core, target, bound):
    pairs = validate(core)
    target.mkdir()
    written = []

    def emit(module, source):
        path = target / f"{module}.lean"
        path.write_text(source, encoding="utf-8", newline="\n")
        written.append(path)

    emit("G510RawBase", BASE + "".join(shard_membership(i) for i in range(11))
         + "#print axioms triangle\n#print axioms edgeLeaf\n"
         + "end HN.G510.RawBridge\n")
    bands = []

    def leaf(i):
        if i < VERTICES:
            return f"vertexLeaf {i} (by decide)"
        edge, t = divmod(i - VERTICES, COLORS)
        if edge < EDGES:
            shard, index = divmod(edge, 250)
            u, v = pairs[edge]
            return f"edgeLeaf {u} {v} {t} (edges{shard:02d}_at {index} {u} {v} rfl) (by decide)"
        u, t = FIXED[i - (VERTICES + COLORS * EDGES)]
        return f"fixedLeaf {u} {t} (by decide)"

    def tree(lo, hi, condition, make_leaf):
        if condition(lo, hi):
            return make_leaf(lo, hi)
        mid = (lo + hi) // 2
        left = tree(lo, mid, condition, make_leaf)
        right = tree(mid, hi, condition, make_leaf)
        return f"combine\n  ({left})\n  ({right})"

    intro = "namespace HN.G510.RawBridge\nset_option maxRecDepth 18000\nset_option maxHeartbeats 0\n\n"

    def band(lo, hi):
        name = f"bridge{len(bands):02d}"
        module = f"G510RawBand{len(bands):02d}"
        bands.append(module)
        proof = tree(lo, hi, lambda a, b: b - a == 1, lambda a, _: leaf(a))
        emit(module, "import G510RawBase\n\n" + intro
             + f"theorem {name} : expected.subsumes (g510_raw {lo} {hi}) :=\n  {proof}\n"
             + f"#print axioms {name}\n\nend HN.G510.RawBridge\n")
        return name

    aggregate = tree(0, ROWS, lambda a, b: b - a <= bound, band)
    emit("G510RawBridge", "".join(f"import {module}\n" for module in bands)
         + "\n" + intro
         + f"theorem core_subsumed : expected.subsumes HN.G510.core.cnf :=\n  {aggregate}\n"
         + "#print axioms core_subsumed\n\nend HN.G510.RawBridge\n")

    (target / "build-order.txt").write_text("".join(f"{p.name}\n" for p in written), encoding="ascii")
    (target / "source.sha256").write_text(
        "".join(f"{sha256(p.read_bytes()).hexdigest()}  {p.name}\n" for p in written), encoding="ascii")
    print(f"G510 ordered input {CORE_SHA}. All {ROWS} rows staged in {len(bands)} proof bands.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("core", type=Path)
    parser.add_argument("target", type=Path)
    parser.add_argument("--bound", type=int, default=420)
    args = parser.parse_args()
    if args.bound < 32:
        parser.error("bridge bands must stop no smaller than the core tile bound")
    stage(args.core, args.target, args.bound)
