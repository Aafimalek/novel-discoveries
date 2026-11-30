#!/usr/bin/env python3
"""Stage the Lean kernel replay and the geometry link of one size-N formula.

usage: stage.py NAME SIZE M CORE.cnf CORE.lrat OUTDIR [--hints H] [--cache C] [--match]
       stage.py NAME SIZE M - - OUTDIR --link-only [--match]

Writes into OUTDIR (a new directory):
  FastRupDriver.lean            the banded RUP driver (copied from order17-lean-c15-c17)
  <T>ProofCore.lean             `rup_core core` over core.cnf
  <T>InputsNNNNN.lean           input-clause theorems, C clauses per module
  <T>KernelBandNNN.lean         RUP replay bands of at most H hints
  <T>KernelTerminal.lean        the band deriving the empty clause (`coreUnsat`)
  <T>CoreOk.lean                tiled kernel check of every core clause (SmallCheck)
  <T>Linked.lean                the exclusion theorem
  build-order.txt, manifest.json
The modules are compiled one at a time by build.sh, in build-order.txt order.
"""

import argparse
import hashlib
import json
import shutil
from pathlib import Path

HERE = Path(__file__).resolve().parent
DRIVER = HERE.parent / "order17-lean-c15-c17" / "FastRupDriver.lean"


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def lean_lit(i):
    """A DIMACS literal as a Lean `Sat.Literal` (Lean index = DIMACS index - 1)."""
    return f"Sat.Literal.pos {i - 1}" if i > 0 else f"Sat.Literal.neg {-i - 1}"


def lean_list(ints):
    return "[" + ", ".join(lean_lit(i) for i in ints) + "]"


def parse_ints(text):
    return [int(x) for x in text.replace(",", " ").split()] if text else []


def case_modules(args, tag, scope, ncore):
    """Clause check and link for a case of a split (`SmallCases`).

    The core clauses pass the base checker, equal a lemma clause (the negated cube of
    another case, proved valid there) or are units of this case's cube.  The link proves
    `Valid N m (cube.map negate)`; with an empty cube also `no_design`."""
    N, m = args.size, args.m
    # names of the validity predicate and its theorems; --csort: coordinate-sorted (m = 1)
    V, Vargs, sem = "Valid", f"{N} {m}", "SmallCases"
    nm = {k: k for k in ("valid_of_cube", "valid_of_lemmas", "AllValid", "no_design_of_valid")}
    if args.mht:
        assert m == 2
        base, hok = f"LatinGap.Small.okClauseMHT {N}", f"(LatinGap.Small.valid_okClauseMHT (N := {N}))"
        V, Vargs, sem = "ValidM", f"{N}", "SmallAllThr"
        nm = {"valid_of_cube": "validM_of_cube", "valid_of_lemmas": "validM_of_lemmas",
              "AllValid": "AllValidM", "no_design_of_valid": "no_design_of_validM (by norm_num)"}
    elif args.cst:
        assert m == 1
        base, hok = f"LatinGap.Small.okClauseCT {N}", f"(LatinGap.Small.valid_okClauseCT (N := {N}))"
        V, Vargs, sem = "ValidC", f"{N}", "SmallAllThr"
        nm = {"valid_of_cube": "validC_of_cube", "valid_of_lemmas": "validC_of_lemmas",
              "AllValid": "AllValidC", "no_design_of_valid": "no_design_of_validC"}
    elif args.mh:
        assert m == 2
        base, hok = f"LatinGap.Small.okClauseMH {N}", f"(LatinGap.Small.valid_okClauseMH (N := {N}))"
        V, Vargs, sem = "ValidM", f"{N}", "SmallMinHighs"
        nm = {"valid_of_cube": "validM_of_cube", "valid_of_lemmas": "validM_of_lemmas",
              "AllValid": "AllValidM", "no_design_of_valid": "no_design_of_validM (by norm_num)"}
    elif args.asym:
        assert m == 2
        base, hok = f"LatinGap.Small.okClauseS {N}", f"(LatinGap.Small.valid_okClauseS (N := {N}))"
        V, Vargs, sem = "ValidS", f"{N}", "SmallAnchorSym"
        nm = {"valid_of_cube": "validS_of_cube", "valid_of_lemmas": "validS_of_lemmas",
              "AllValid": "AllValidS", "no_design_of_valid": "no_design_of_validS"}
    elif args.csort:
        assert m == 1
        base, hok = f"LatinGap.Small.okClauseC {N}", f"(LatinGap.Small.valid_okClauseC (N := {N}))"
        V, Vargs, sem = "ValidC", f"{N}", "SmallCoordSort"
        nm = {"valid_of_cube": "validC_of_cube", "valid_of_lemmas": "validC_of_lemmas",
              "AllValid": "AllValidC", "no_design_of_valid": "no_design_of_validC"}
    elif args.match:
        assert m == 1
        base, hok = f"LatinGap.Small.okClauseM {N}", f"(LatinGap.Small.valid_okClauseM (N := {N}))"
    else:
        base, hok = (f"LatinGap.Small.okClause {N} {m}",
                     f"(LatinGap.Small.valid_okClause (N := {N}) (m := {m}))")
    cube = parse_ints(args.cube)
    lemmas = [(t, parse_ints(c)) for t, c in (x.split(":", 1) for x in args.lemma)]
    lemma_list = "[" + ",\n    ".join(f"({lean_list(c)}.map Sat.Literal.negate)"
                                      for _, c in lemmas) + "]"
    # a lemma name ending in "!" is a case proved for plain `Valid N m`, one ending in "~"
    # a case proved for `ValidS N`; lift it to the predicate of this case
    lift = {"ValidS": "LatinGap.Small.validS_of_valid ",
            "ValidC": "LatinGap.Small.validC_of_valid ", "Valid": "",
            "ValidM": "LatinGap.Small.validM_of_valid "}[V]
    liftS = {"ValidM": "LatinGap.Small.validM_of_validS "}.get(V, "")
    all_valid = "trivial"
    for t, _ in reversed(lemmas):
        pre = lift if t.endswith("!") else liftS if t.endswith("~") else ""
        all_valid = (f"And.intro ({pre}LatinGap.Small.{t.rstrip('!~').upper()}.valid) "
                     f"({all_valid})")
    imports = "".join(f"import {t.rstrip('!~').upper()}Linked\n" for t, _ in lemmas)
    yield f"{tag}CoreOk", f'''import {tag}ProofCore
import {sem}
import SmallCheck

namespace {scope}

/-- The cube of case `{args.name}` (its units are assumptions of the case formula). -/
def cube : List Sat.Literal := {lean_list(cube)}

/-- Valid lemma clauses: negated cubes of the cases imported by `{tag}Linked`. -/
def lemmas : List (List Sat.Literal) :=
  {lemma_list}

/-- The clause checker of case `{args.name}`. -/
def chk (c : List Sat.Literal) : Bool :=
  ({base} c || lemmas.any (LatinGap.Small.clEqb c)) || LatinGap.Small.unitOf cube c

-- Every clause of the refuted core passes the checker.
rup_core_check {scope}.core {ncore} coreOk {scope}.chk

end {scope}

#print axioms {scope}.coreOk
'''
    final = "" if cube else f'''
/-- No linear saturated order-6 design of size {N} has minimum frequency {m}. -/
theorem no_design {{D : Design 6}} (hL : Linear D) (hS : Saturated D) (hC : D.card = {N})
    (hmin : ∀ x, {m} ≤ freq D x) {{x : Label 6}} (hx : freq D x = {m}) : False :=
  {nm["no_design_of_valid"]} valid hL hS hC hmin hx
'''
    yield f"{tag}Linked", f'''import {tag}KernelTerminal
import {tag}CoreOk
{imports}
/-! Case `{args.name}`: size {N}, minimum frequency {m}, cube `{args.cube or ""}`. -/

namespace LatinGap.Small.{tag}

open LatinGap LatinGap.Small

theorem lemmasValid : {nm["AllValid"]} {Vargs} {scope}.lemmas :=
  {all_valid}

/-- The negated cube is valid for every normalized design. -/
theorem valid : {V} {Vargs} ({scope}.cube.map Sat.Literal.negate) :=
  {nm["valid_of_cube"]} ({nm["valid_of_lemmas"]} {hok} {scope}.lemmas lemmasValid.mem) {scope}.cube _
    {scope}.coreUnsat {scope}.coreOk
{final}
end LatinGap.Small.{tag}

#print axioms LatinGap.Small.{tag}.valid
''' + ("" if cube else f"#print axioms LatinGap.Small.{tag}.no_design\n")


def isopin_modules(args, tag, scope, ncore):
    """Isolated all-frequency-3 case of minimum one (SmallIsoPin): the cube is `isoCube`,
    the seven pinned unit clauses pass `chkPin`, and the link is `validC_of_isoPin`."""
    N = args.size
    assert args.m == 1 and not args.lemma
    yield f"{tag}CoreOk", f'''import {tag}ProofCore
import SmallIsoPin
import SmallCheck

namespace {scope}

/-- The cube of case `{args.name}`: `LatinGap.Small.isoCube`. -/
def cube : List Sat.Literal := LatinGap.Small.isoCube

/-- The clause checker of case `{args.name}` (base, pinned units, cube units). -/
def chk (c : List Sat.Literal) : Bool :=
  (LatinGap.Small.okClauseCT {N} c || LatinGap.Small.chkPin c) || LatinGap.Small.unitOf cube c

-- Every clause of the refuted core passes the checker.
rup_core_check {scope}.core {ncore} coreOk {scope}.chk

end {scope}

#print axioms {scope}.coreOk
'''
    yield f"{tag}Linked", f'''import {tag}KernelTerminal
import {tag}CoreOk

/-! Case `{args.name}`: size {N}, minimum frequency 1, isolated anchor word, frequencies three. -/

namespace LatinGap.Small.{tag}

open LatinGap LatinGap.Small

/-- The negated cube is valid for every normalized, coordinate-sorted design. -/
theorem valid : ValidC {N} ({scope}.cube.map Sat.Literal.negate) :=
  validC_of_isoPin (LatinGap.Small.valid_okClauseCT (N := {N})) _ {scope}.coreUnsat {scope}.coreOk

end LatinGap.Small.{tag}

#print axioms LatinGap.Small.{tag}.valid
'''


def link_modules(args, tag, scope, ncore):
    """The tiled clause check (imports the core definition only) and the geometry link."""
    if args.isopin:
        yield from isopin_modules(args, tag, scope, ncore)
        return
    if args.cube is not None or args.lemma:
        yield from case_modules(args, tag, scope, ncore)
        return
    if args.match:
        assert args.m == 1
        checker, link_thm, sem = f"LatinGap.Small.okClauseM {args.size}", "no_design_of_refutation_match", "SmallMatchLink"
    else:
        checker, link_thm, sem = f"LatinGap.Small.okClause {args.size} {args.m}", "no_design_of_refutation", "SmallSemantics"
    core_ok = f"{tag}CoreOk"
    yield core_ok, f'''import {tag}ProofCore
import {sem}
import SmallCheck

namespace {scope}

-- Every clause of the refuted core passes the semantic clause checker.
rup_core_check {scope}.core {ncore} coreOk ({checker})

end {scope}

#print axioms {scope}.coreOk
'''
    yield f"{tag}Linked", f'''import {tag}KernelTerminal
import {core_ok}

/-! Geometry link for case `{args.name}`: size {args.size}, minimum frequency {args.m}. -/

namespace LatinGap.Small.{tag}

open LatinGap

/-- No linear saturated order-6 design of size {args.size} has minimum frequency {args.m}. -/
theorem no_design {{D : Design 6}} (hL : Linear D) (hS : Saturated D) (hC : D.card = {args.size})
    (hmin : ∀ x, {args.m} ≤ freq D x) {{x : Label 6}} (hx : freq D x = {args.m}) : False :=
  {link_thm} _ {scope}.coreUnsat {scope}.coreOk hL hS hC hmin hx

end LatinGap.Small.{tag}

#print axioms LatinGap.Small.{tag}.no_design
'''


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("name")
    ap.add_argument("size", type=int)
    ap.add_argument("m", type=int)
    ap.add_argument("core", type=Path)
    ap.add_argument("lrat", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("--hints", type=int, default=45000)
    ap.add_argument("--cache", type=int, default=1024)
    ap.add_argument("--match", action="store_true", help="minimum one with matching clauses")
    ap.add_argument("--isopin", action="store_true",
                    help="isolated all-frequency-3 case of minimum one (SmallIsoPin)")
    ap.add_argument("--mht", action="store_true",
                    help="minimum two, min-highs and all-coordinate thresholds (SmallAllThr)")
    ap.add_argument("--cst", action="store_true",
                    help="minimum one, coordinate-sorted and all-coordinate thresholds (SmallAllThr)")
    ap.add_argument("--mh", action="store_true",
                    help="minimum two with anchor-symmetry and min-highs clauses (SmallMinHighs)")
    ap.add_argument("--asym", action="store_true",
                    help="minimum two with anchor-symmetry clauses (SmallAnchorSym)")
    ap.add_argument("--csort", action="store_true",
                    help="minimum one, matching and coordinate-sorting clauses (SmallCoordSort)")
    ap.add_argument("--cube", default=None,
                    help="DIMACS literals of the case cube (comma separated; '' for none)")
    ap.add_argument("--lemma", action="append", default=[],
                    help="NAME:CUBE  the negated cube of case NAME is a lemma clause")
    ap.add_argument("--link-only", action="store_true",
                    help="(re)write only the CoreOk and Linked modules of an existing stage")
    args = ap.parse_args()
    out = args.out
    if args.link_only:
        tag = args.name.upper()
        ncore = int((out / "core.cnf").read_bytes().splitlines()[0].split()[3])
        for module, text in link_modules(args, tag, f"Euler.Small.{tag}", ncore):
            (out / f"{module}.lean").write_text(text, encoding="utf-8", newline="\n")
        order = (out / "build-order.txt").read_text(encoding="utf-8").split()
        if f"{tag}CoreOk" not in order:
            order.insert(order.index(f"{tag}Linked"), f"{tag}CoreOk")
        (out / "build-order.txt").write_text("\n".join(order) + "\n", encoding="utf-8", newline="\n")
        manifest = json.loads((out / "manifest.json").read_text(encoding="utf-8"))
        manifest["modules"] = order
        (out / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8",
                                           newline="\n")
        print("wrote link modules", ncore)
        return
    out.mkdir(parents=True)
    tag = args.name.upper()
    scope = f"Euler.Small.{tag}"
    shutil.copyfile(args.core, out / "core.cnf")
    shutil.copyfile(DRIVER, out / "FastRupDriver.lean")
    order = ["FastRupDriver"]

    def lean(module, text):
        (out / f"{module}.lean").write_text(text, encoding="utf-8", newline="\n")
        order.append(module)

    lines = [r.split() for r in (out / "core.cnf").read_bytes().splitlines()
             if r.strip() and not r.startswith(b"c")]
    header, *initial = lines
    assert header[:2] == [b"p", b"cnf"] and len(initial) == int(header[3])
    live = {i: b" ".join(r[:-1]) for i, r in enumerate(initial, 1)}
    core_module = f"{tag}ProofCore"
    lean(core_module, f'import FastRupDriver\n\nnamespace {scope}\n\n'
         f'rup_core core (include_str "core.cnf")\n\nend {scope}\n')
    last = core_module
    for lo in range(1, len(initial) + 1, args.cache):
        hi = min(lo + args.cache - 1, len(initial))
        module = f"{tag}Inputs{lo:05}"
        lean(module, f'import {last}\n\nrup_core_inputs {scope}.core {lo} {hi} '
             f'(include_str "core.cnf")\n')
        last = module

    seeds, steps, in_band = {}, [], set()
    state = {"hints": 0, "bands": 0, "last": last, "last_id": len(initial)}
    additions = 0
    done = False

    def finish(empty):
        state["bands"] += 1
        module = f"{tag}KernelTerminal" if empty else f"{tag}KernelBand{state['bands']:03}"
        endpoint = "coreUnsat" if empty else f"through{state['last_id']}"
        (out / f"{module}.seeds.lrat").write_bytes(b"".join(
            b"%d " % i + c + b" 0 0\n" for i, c in sorted(seeds.items())))
        (out / f"{module}.steps.lrat").write_bytes(b"".join(steps))
        lean(module, f'import {state["last"]}\n\nnamespace {scope}\n\n'
             f'rup_kernel_band {scope}.core {endpoint} (include_str "core.cnf")\n'
             f'  (include_str "{module}.seeds.lrat") (include_str "{module}.steps.lrat")\n\n'
             f'#print axioms {scope}.{endpoint}\n\nend {scope}\n')
        state["last"] = module
        seeds.clear(); steps.clear(); in_band.clear()
        state["hints"] = 0

    for raw in args.lrat.read_bytes().splitlines(keepends=True):
        f = raw.split()
        if f[1] == b"d":
            for x in f[2:-1]:
                live.pop(int(x), None)
            continue
        assert not done
        rid = int(f[0])
        z = f.index(b"0", 1)
        clause = f[1:z]
        hints = [int(h) for h in f[z + 1:-1]]
        assert hints and all(h > 0 and h in live for h in hints), rid
        if steps and state["hints"] + len(hints) > args.hints:
            finish(False)
        for h in hints:
            if h not in in_band:
                seeds[h] = live[h]
        steps.append(raw if raw.endswith(b"\n") else raw + b"\n")
        state["hints"] += len(hints)
        additions += 1
        state["last_id"] = rid
        in_band.add(rid)
        live[rid] = b" ".join(clause)
        if not clause:
            done = True
            finish(True)
    assert done, "proof does not derive the empty clause"

    for module, text in link_modules(args, tag, scope, len(initial)):
        lean(module, text)
    (out / "build-order.txt").write_text("\n".join(order) + "\n", encoding="utf-8", newline="\n")
    manifest = {"name": args.name, "size": args.size, "minimum": args.m,
                "core_sha256": sha(out / "core.cnf"), "lrat_sha256": sha(args.lrat),
                "driver_sha256": sha(out / "FastRupDriver.lean"), "core_clauses": len(initial),
                "additions": additions, "bands": state["bands"], "hint_budget": args.hints,
                "modules": order}
    (out / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8",
                                       newline="\n")
    print(json.dumps({k: manifest[k] for k in ("core_clauses", "additions", "bands")}))


if __name__ == "__main__":
    main()
