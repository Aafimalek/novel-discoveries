#!/usr/bin/env python3
"""Stage the geometry-to-core proofs for the three pinned all-used cases."""

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile


PACKET_SHA = "40d1d3df262d8ee455f11d16bd9fb2ae0d4d49a3c93407e174703029b1d7fb88"
CASES = {
    15: (
        "111,1012,2203,3310",
        "fa1092902ffe57cbcd4ea99c8a275d93b2221fabdd9c6fef059ff5ef8daab52b",
        "dcff99c040007aa78519e581b7f147b7b81eb5da81129a1fdede015df012a7ed",
    ),
    16: (
        "111,1012,2203,3320",
        "5f6f6f9c53fec3ba22335ac830fa665a05fd12ade837e09f4917d200585660f4",
        "95bba31d8aa4669a480d4fa7c152b2378964123c90667014608b43df323b8ecf",
    ),
    17: (
        "111,1022,2203,3330",
        "94f6123c65cf55345533383de77f33f05a383d7aeba9d7b9fb5d766480823814",
        "4ba2a1c35f8a34a0a2d6669ea429ebb0bec6c735d113aca7a96213e476010e08",
    ),
}


def check(path, expected):
    actual = hashlib.sha256(path.read_bytes()).hexdigest()
    if actual != expected:
        raise SystemExit(f"{path}: expected {expected}, got {actual}")


def replace_once(source, old, new):
    if source.count(old) != 1:
        raise SystemExit(f"unexpected pinned template around {old!r}")
    return source.replace(old, new)


def write(path, source):
    path.write_text(source, encoding="utf-8", newline="\n")


def plan(verification, original, raw, out, case, codes, terminal, theorem):
    packet = verification / "order17-lean-c13-geometry-link" / "euler-c13-geometry-replay.tar.gz"
    check(packet, PACKET_SHA)
    with tarfile.open(packet) as archive:
        planner = archive.extractfile("./plan.py").read().decode("utf-8")
        arithmetic = archive.extractfile("./verify-recipe-arithmetic.py").read().decode("utf-8")
        (out / "ArchiveCoreBlocks.lean").write_bytes(archive.extractfile("./ArchiveCoreBlocks.lean").read())
    # Select witnesses by signed multiset, retaining the original ordered
    # row for local computation and the raw ordered row for the solver proof.
    clause_loop = "for pos,(clause,rec) in enumerate(zip(original,recipes)):\n"
    planner = replace_once(planner, clause_loop, clause_loop + "    clause = tuple(sorted(clause))\n")
    planner = replace_once(planner, "by_exact.get(clause)", "by_exact.get(tuple(sorted(clause)))")
    arithmetic = replace_once(arithmetic, "assert actual==g==c,", "assert actual==g and sorted(actual)==sorted(c),")
    write(out / "plan.py", planner)
    write(out / "verify-recipe-arithmetic.py", arithmetic)
    subprocess.run(
        [sys.executable, str(out / "plan.py"), "--original", str(original),
         "--core", str(raw), "--codes", codes, "--bridge", case, "--core-module", terminal,
         "--core-theorem", theorem, "--out", str(out)], check=True,
    )
    subprocess.run([sys.executable, str(out / "verify-recipe-arithmetic.py")], cwd=out, check=True)


def lean_list(values):
    return "[" + ", ".join(map(str, values)) + "]"


def sat_clause(row):
    expr = "Sat.Clause.nil"
    for lit in reversed(row):
        polarity = "pos" if lit > 0 else "neg"
        expr = f"Sat.Clause.cons (Sat.Literal.{polarity} {abs(lit) - 1}) ({expr})"
    return expr


def recipe_arguments(name, params, index, pairs):
    if name in {"anchors", "pins"}:
        return f"{index} rfl"
    if name == "saturation":
        return f"{index} (by decide) rfl"
    if name == "support":
        return f"{params[0]} {index} rfl"
    if name == "degreeRow":
        return f"{params[0]} {params[1]} {params[2]} {index} (by decide) rfl"
    if name == "degreeOrder":
        return f"{4 * pairs.index(params) + index} rfl"
    if name in {"projectionLo", "projectionHi"}:
        return f"{params[0]} {index} (by decide) rfl"
    if name in {"excessLo", "excessHi"}:
        return f"{params[0]} {params[1]} {index} (by decide) rfl"
    if name == "lex":
        group, a, depth, pattern = params
        return f"{group} {a} {a + 1} {depth} {pattern} {index + 2} (by decide) (by decide) (by decide) rfl"
    raise ValueError(f"no kernel witness for {name}")


def balancing_tree(start, stop, leaf, join):
    if stop == start + 1:
        return leaf(start)
    middle = (start + stop) // 2
    return join(balancing_tree(start, middle, leaf, join), balancing_tree(middle, stop, leaf, join))


def support_arguments(pair, index):
    if index == 0:
        return "backward", f"{pair} rfl"
    if index <= 36:
        return "forward", f"{pair} {index - 1} (by decide) rfl"
    row, kind = divmod(index - 37, 3)
    if not (0 <= row <= 34) or (row == 34 and kind == 2):
        raise ValueError(f"unexpected support-block index {index}")
    name = ("start", "carry", "stop")[kind] if row < 34 else ("start", "stop")[kind]
    return name, f"{pair} {row} (by decide) rfl"


def gen_geometry(source, out, case, codes, max_rows, fast_support):
    rows = json.loads((source / "plan.json").read_text(encoding="utf-8"))
    meta = json.loads((source / "case.json").read_text(encoding="utf-8"))
    declared = f"LatinGap.PairEncoding.{case}Linked"
    members = []
    preamble = f"""namespace {declared}
open SatGeometryTransport
set_option maxRecDepth 18000
set_option maxHeartbeats 0

"""
    common = """(v : Nat → Bool) (modeled : ∀ c ∈ archiveAllUsedCNF codes, NumberedHolds v c)"""

    def combine_formula(left, right):
        return f"Sat.Fmla.and ({left}) ({right})"

    def combine_proof(left, right):
        return f"SatGeometryTransport.satAnd ({left}) ({right})"

    def leaf_formula(i):
        return f"Sat.Fmla.one ({sat_clause(rows[i][0])})"

    def leaf_proof(i):
        raw, block, data, row_index, ordered, _ = rows[i]
        if fast_support and block == "support":
            lemma, args = support_arguments(data[0], row_index)
            mem = f"SupportGeometryFast.{lemma} (codes := codes) (row := {lean_list(ordered)}) {args}"
        else:
            args = recipe_arguments(block, data, row_index, meta["degreeOrderPairs"])
            mem = f"ArchiveCoreBlocks.{block} (codes := codes) (c := {lean_list(ordered)}) {args}"
        if raw == ordered:
            return f"satOrderedLeaf modeled ({mem})"
        return f"satRawLeaf (raw := {lean_list(raw)}) modeled ({mem}) rfl"

    def partition(start, stop):
        if stop - start <= max_rows:
            number = len(members)
            module = f"{case}GeometryBand{number:02d}"
            members.append(module)
            formula = balancing_tree(start, stop, leaf_formula, combine_formula)
            proof = balancing_tree(start, stop, leaf_proof, combine_proof)
            source = f"""import {case}GeometryCodes

{preamble}def band{number:02d} : Sat.Fmla :=
  {formula}

theorem satBand{number:02d} {common} :
    (dimacsSatValuation v).satisfies_fmla band{number:02d} :=
  {proof}
end {declared}
"""
            write(out / f"{module}.lean", source)
            return f"band{number:02d}", f"satBand{number:02d} v modeled"
        middle = (start + stop) // 2
        left, lp = partition(start, middle)
        right, rp = partition(middle, stop)
        return combine_formula(left, right), combine_proof(lp, rp)

    fast_import = "import SupportGeometryFast\n" if fast_support else ""
    write(out / f"{case}GeometryCodes.lean", f"""import SatGeometryTransport
{fast_import}

namespace {declared}
def codes : List Nat := [{codes}]
end {declared}
""")
    formula, proof = partition(0, len(rows))
    imports = "".join(f"import {module}\n" for module in members)
    write(out / f"{case}GeometryCore.lean", f"""{imports}
{preamble}def coreFormula : Sat.Fmla :=
  {formula}

theorem geometryModel_satisfiesCore {common} :
    (dimacsSatValuation v).satisfies_fmla coreFormula :=
  {proof}

theorem archiveNoModel_of_core (refuted : coreFormula.proof Sat.Clause.nil) :
    ¬ ∃ v : ℕ → Bool, ∀ c ∈ archiveAllUsedCNF codes, NumberedHolds v c := by
  rintro ⟨v, modeled⟩
  exact refuted _ (geometryModel_satisfiesCore v modeled)

#print axioms geometryModel_satisfiesCore
#print axioms archiveNoModel_of_core
end {declared}
""")
    theorem, terminal = meta["coreTheorem"], meta["coreModule"]
    write(out / f"{case}Linked.lean", f"""import {case}GeometryCore
import {terminal}

{preamble}theorem exactRawCore : coreFormula = Euler.Batch.{case}.core.cnf := by
  rfl

theorem noNumberedArchiveModel :
    ¬ ∃ v : ℕ → Bool, ∀ c ∈ archiveAllUsedCNF codes, NumberedHolds v c := by
  apply archiveNoModel_of_core
  rw [exactRawCore]
  exact {theorem}

theorem allUsed_geometry_except_{case.lower()} {{D : Design 6}} (lin : Linear D)
    (sat : Saturated D) (size : D.card=17) (min : ∀ x : Label 6, 2 ≤ freq D x)
    (allused : ∀ (i j : Coord) (a b : Fin 6), i ≠ j →
      freq D (i,a)=2 → freq D (j,b)=2 → Used D (i,a) (j,b)) :
    ∃ cs ∈ remainingAllUsedDiagrams [codes], ∃ v : ℕ → Bool,
      ∀ c ∈ archiveAllUsedCNF cs, NumberedHolds v c := by
  refine allUsed_geometry_only_remaining lin sat size min allused [codes] ?_
  intro cs h
  have hcs : cs = codes := List.mem_singleton.mp h
  subst cs
  exact noNumberedArchiveModel

#print axioms exactRawCore
#print axioms noNumberedArchiveModel
#print axioms allUsed_geometry_except_{case.lower()}
end {declared}
""")
    return [f"{case}GeometryCodes", *members, f"{case}GeometryCore", f"{case}Linked"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", type=int, choices=CASES)
    parser.add_argument("original", type=Path)
    parser.add_argument("core", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--max-rows", type=int, default=512)
    parser.add_argument("--stage-dependencies", action="store_true")
    parser.add_argument("--terminal-module")
    parser.add_argument("--terminal-theorem")
    parser.add_argument("--fast-support", action="store_true")
    args = parser.parse_args()
    if args.max_rows < 1:
        parser.error("--max-rows must be positive")
    case = f"C{args.case}"
    codes, original_sha, core_sha = CASES[args.case]
    check(args.original, original_sha)
    check(args.core, core_sha)
    here = Path(__file__).resolve().parent
    verification = here.parent
    out = args.output.resolve()
    out.mkdir()
    recipe_dir = out / "recipe"
    recipe_dir.mkdir()
    terminal = args.terminal_module or f"{case}KernelTerminal"
    theorem = args.terminal_theorem or f"Euler.Batch.{case}.coreUnsat"
    plan(verification, args.original.resolve(), args.core.resolve(), recipe_dir,
         case, codes, terminal, theorem)
    order = []
    if args.stage_dependencies:
        source = verification / "order17-lean-c14-archived-first627" / "stage-geometry-build.py"
        spec = importlib.util.spec_from_file_location("c14_geometry_dependencies", source)
        dependency_stage = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(dependency_stage)
        order += dependency_stage.geometry_dependencies(verification, recipe_dir, out)
    shutil.copyfile(here / "SatGeometryTransport.lean", out / "SatGeometryTransport.lean")
    order += ["SatGeometryTransport"]
    if args.fast_support:
        shutil.copyfile(here / "SupportGeometryFast.lean", out / "SupportGeometryFast.lean")
        order.append("SupportGeometryFast")
    order += gen_geometry(recipe_dir, out, case, codes, args.max_rows, args.fast_support)
    write(out / "build-order.txt", "".join(f"{module}.lean\n" for module in order))
    print(f"{case}: {len(order)} build units through the final link")


if __name__ == "__main__":
    main()
