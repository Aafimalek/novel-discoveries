#!/usr/bin/env python3
"""Stage the Lean kernel replay and the geometry link of one size-N formula.

usage: stage.py NAME SIZE M CORE.cnf CORE.lrat OUTDIR [--hints H] [--cache C]

Writes into OUTDIR (a new directory):
  FastRupDriver.lean            the banded RUP driver (copied from order17-lean-c15-c17)
  <T>ProofCore.lean             `rup_core core` over core.cnf
  <T>InputsNNNNN.lean           input-clause theorems, C clauses per module
  <T>KernelBandNNN.lean         RUP replay bands of at most H hints
  <T>KernelTerminal.lean        the band deriving the empty clause (`coreUnsat`)
  <T>Linked.lean                checker run (`decide +kernel`) and the exclusion theorem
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
    args = ap.parse_args()
    out = args.out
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

    link = f"{tag}Linked"
    lean(link, f'''import {tag}KernelTerminal
import SmallSemantics

/-! Geometry link for case `{args.name}`: size {args.size}, minimum frequency {args.m}. -/

namespace LatinGap.Small.{tag}

open LatinGap

/-- Every clause of the refuted core passes the semantic clause checker. -/
theorem coreOk : ({scope}.core.cnf).all (okClause {args.size} {args.m}) = true := by
  decide +kernel

/-- No linear saturated order-6 design of size {args.size} has minimum frequency {args.m}. -/
theorem no_design {{D : Design 6}} (hL : Linear D) (hS : Saturated D) (hC : D.card = {args.size})
    (hmin : ∀ x, {args.m} ≤ freq D x) {{x : Label 6}} (hx : freq D x = {args.m}) : False :=
  no_design_of_refutation _ {scope}.coreUnsat coreOk hL hS hC hmin hx

end LatinGap.Small.{tag}

#print axioms LatinGap.Small.{tag}.coreOk
#print axioms LatinGap.Small.{tag}.no_design
''')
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
