#!/usr/bin/env python3
"""Stage independent Lean modules for the pinned negative-phase C17 replay."""

import argparse
from collections import Counter
import json
from pathlib import Path
import shutil

from stage_smoke import digest, emit_band, put


CORE = "4ba2a1c35f8a34a0a2d6669ea429ebb0bec6c735d113aca7a96213e476010e08"
TRACE = "f90890b83cf489bbfcc3d681cf072327bea22388441097ee40039503a189e531"
ORIGINALS, VARIABLES = 11501, 10646
ORIGIN = "Euler.Batch.C17.core"
SCOPE = "Euler.ParallelC17"


def reuse_local(previous, out, manifest):
    earlier = json.loads((previous / "manifest.json").read_bytes())
    if any(earlier[key] != manifest[key] for key in ("lean", "core", "trace")):
        raise ValueError("cannot reuse a different core, trace, or Lean version")
    reused = []
    for unit in manifest["units"]:
        module = unit["module"]
        obj = f"{module}.olean"
        receipt = f"{obj}.sha256"
        if not (previous / receipt).exists() or not (previous / obj).is_file():
            continue
        fields = (previous / receipt).read_text().split()
        if len(fields) != 2 or fields[1] != obj or digest(previous / obj) != fields[0]:
            continue
        inputs = [name for name in manifest["sources"] if name.startswith(f"{module}.")]
        if any(earlier["sources"].get(name) != manifest["sources"][name]
               or digest(previous / name) != manifest["sources"][name] for name in inputs):
            continue
        shutil.copyfile(previous / obj, out / obj)
        shutil.copyfile(previous / receipt, out / receipt)
        log = previous / f"{module}.log"
        if log.exists():
            shutil.copyfile(log, out / log.name)
        reused.append(module)
    print(f"Reused {len(reused)} local objects with byte-identical source inputs: {', '.join(reused)}")


def read_additions(path):
    rows = []
    with path.open() as stream:
        for line in stream:
            fields = list(map(int, line.split()))
            split = fields.index(0, 1)
            if not fields or fields[-1] != 0:
                raise ValueError(f"unterminated addition in {path}")
            rows.append((fields[0], tuple(fields[1:split]), tuple(fields[split + 1:-1])))
    return rows


def stage(source, out, after_band, previous):
    manifest = json.loads((source / "manifest.json").read_bytes())
    if (manifest["case"], manifest["profile"], manifest["core_sha256"], manifest["trace_sha256"]) != (
            17, "length-stable-negative", CORE, TRACE):
        raise ValueError("expected the pinned negative-phase C17 profile")
    for name, expected in manifest["sources"].items():
        if digest(source / name) != expected:
            raise ValueError(f"staged source hash changed for {name}")
    if digest(source / "core.cnf") != CORE:
        raise ValueError("unexpected original core hash")
    core_rows = [row.split() for row in (source / "core.cnf").read_text().splitlines()
                 if row.strip() and not row.startswith("c")]
    if tuple(core_rows[0]) != ("p", "cnf", str(VARIABLES), str(ORIGINALS)):
        raise ValueError("unexpected original DIMACS header")
    known = {i: tuple(map(int, clause[:-1])) for i, clause in enumerate(core_rows[1:], 1)}
    bands = [unit for unit in manifest["units"] if unit["kind"] == "band"]
    if not 0 <= after_band < len(bands):
        raise ValueError("join must leave at least the terminal band")
    existing = [unit["module"] for unit in manifest["units"] if unit["kind"] == "input"]
    prepared, used = [], Counter()
    last = ORIGINALS
    for unit in bands:
        tag = unit["module"]
        seed_rows = read_additions(source / f"{tag}.seeds.lrat")
        seeds = {raw: clause for raw, clause, hints in seed_rows if not hints}
        if len(seeds) != len(seed_rows) or any(known.get(raw) != clause for raw, clause in seeds.items()):
            raise ValueError(f"seed content mismatch in {tag}")
        steps = read_additions(source / f"{tag}.steps.lrat")
        available = set(seeds)
        for raw, clause, hints in steps:
            if raw <= last or not hints or any(hint not in available for hint in hints):
                raise ValueError(f"unexpected RUP addition {raw} in {tag}")
            known[raw] = clause
            available.add(raw)
            last = raw
        used.update(raw for raw in seeds if raw > ORIGINALS)
        prepared.append((tag, seeds, steps))
    additions = sum(len(steps) for _, _, steps in prepared)
    hints = sum(len(hints) for _, _, steps in prepared for _, _, hints in steps)
    if (additions, hints, len(known[last])) != (31451, 5207857, 0):
        raise ValueError("unexpected full trace endpoint")

    out.mkdir()
    bridge = Path(__file__).with_name("ParallelBandBridge.lean")
    shutil.copyfile(bridge, out / bridge.name)
    join_import = bands[after_band - 1]["module"] if after_band else existing[-1]
    parent = join_import
    units = []
    for index, (tag, seeds, steps) in enumerate(prepared[after_band:], after_band):
        module = f"Local{tag}"
        link = f"Link{tag}"
        terminal = index + 1 == len(prepared)
        exported = {raw for raw, _, _ in steps if raw in used or (terminal and raw == last)}
        emit_band(out, module, SCOPE, VARIABLES, seeds, steps, exported)
        final = (f"\nnamespace Euler.Batch.C17\nrup_publish_clause {ORIGIN} {last} coreUnsat\n"
                 "#print axioms Euler.Batch.C17.coreUnsat\nend Euler.Batch.C17\n") if terminal else ""
        put(out, f"{link}.lean", f'''import {parent}
import ParallelBandBridge
import {module}

rup_link_band {ORIGIN} {SCOPE}.{module}.localCore {ORIGINALS}
  (include_str "{module}.imports.lrat") (include_str "{module}.exports.lrat")
{final}''')
        parent = link
        units.append({"module": module, "link": link, "seeds": len(seeds), "exports": len(exported),
                      "additions": len(steps), "hints": sum(len(hints) for _, _, hints in steps)})
    totals = {k: sum(unit[k] for unit in units) for k in ("seeds", "exports", "additions", "hints")}
    sources = {path.name: digest(path) for path in sorted(out.iterdir())}
    result = {"lean": manifest["lean"], "core": CORE, "trace": TRACE, "core_import": existing[-1],
              "join_import": join_import, "after_band": after_band, "terminal_raw": last,
              "units": units, "totals": totals, "sources": sources}
    put(out, "manifest.json", json.dumps(result, indent=2) + "\n")
    print(f"{len(units)} local modules and {len(units)} links through raw ID {last}: {totals}")
    smallest = min(units, key=lambda unit: unit["hints"])
    print(f"Smallest full-profile local module: {smallest}")
    if previous is not None:
        reuse_local(previous, out, result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("serial_stage", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--after-band", type=int, default=0, metavar="K",
                        help="import checked serial band K, then stage only its suffix")
    parser.add_argument("--reuse-local", type=Path,
                        help="reuse previously checked local objects when all module inputs match")
    args = parser.parse_args()
    stage(args.serial_stage, args.out, args.after_band, args.reuse_local)
