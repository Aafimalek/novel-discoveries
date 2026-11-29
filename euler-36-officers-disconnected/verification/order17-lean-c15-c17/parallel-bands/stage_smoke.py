#!/usr/bin/env python3
"""Stage two independent modules in the dependency cone of pinned C17 row 14042."""

import argparse
import hashlib
from pathlib import Path


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def put(out, name, text):
    (out / name).write_text(text, encoding="ascii", newline="\n")


def fmt(*row):
    return " ".join(map(str, row)) + "\n"


def emit_band(out, name, scope, variables, seeds, steps, exported):
    seed_rows = sorted(seeds.items())
    dense = {id: n for n, (id, _) in enumerate(seed_rows, 1)}
    dense.update((id, n) for n, (id, _, _) in enumerate(steps, len(dense) + 1))
    put(out, f"{name}.cnf", fmt("p", "cnf", variables, len(seeds)) +
        "".join(fmt(*row, 0) for _, row in seed_rows))
    put(out, f"{name}.seeds.lrat", "".join(fmt(dense[id], *row, 0, 0) for id, row in seed_rows))
    put(out, f"{name}.steps.lrat", "".join(fmt(dense[id], *row, 0, *(dense[h] for h in hints), 0)
                                           for id, row, hints in steps))
    put(out, f"{name}.imports.lrat", "".join(fmt(dense[id], *row, 0, id, 0) for id, row in seed_rows))
    put(out, f"{name}.exports.lrat", "".join(fmt(id, *row, 0, dense[id], 0)
                                             for id, row, _ in steps if id in exported))
    namespace = f"{scope}.{name}"
    put(out, f"{name}.lean", f'''import FastRupDriver

namespace {namespace}
rup_core localCore (include_str "{name}.cnf")
rup_core_inputs {namespace}.localCore 1 {len(seeds)} (include_str "{name}.cnf")
rup_kernel_band {namespace}.localCore checkedLocalLast
  (include_str "{name}.cnf") (include_str "{name}.seeds.lrat") (include_str "{name}.steps.lrat")
#print axioms {namespace}.checkedLocalLast
end {namespace}
''')


def stage(core, trace, out, hybrid):
    assert digest(core) == "4ba2a1c35f8a34a0a2d6669ea429ebb0bec6c735d113aca7a96213e476010e08"
    assert digest(trace) == "f90890b83cf489bbfcc3d681cf072327bea22388441097ee40039503a189e531"
    header, *initial = [row.split() for row in core.read_text().splitlines()
                        if row.strip() and not row.startswith("c")]
    assert len(initial) == int(header[3]) and all(row[-1] == "0" for row in initial)
    original, live = len(initial), {i: tuple(map(int, row[:-1])) for i, row in enumerate(initial, 1)}
    additions = {}
    endpoint, split_id = 14042, 14005
    with trace.open() as stream:
        for row in stream:
            fields = row.split()
            raw = int(fields[0])
            if fields[1] == "d":
                for id in map(int, fields[2:-1]):
                    live.pop(id, None)
                continue
            split = fields.index("0", 1)
            clause, hints = tuple(map(int, fields[1:split])), tuple(map(int, fields[split + 1:-1]))
            assert raw > original and hints and all(h > 0 and h in live for h in hints)
            additions[raw] = clause, hints
            live[raw] = clause
            if raw == endpoint:
                break
    visited, pending = set(), [endpoint]
    while pending:
        raw = pending.pop()
        if raw > original and raw not in visited:
            visited.add(raw)
            pending.extend(additions[raw][1])
    original_clauses = [tuple(map(int, row[:-1])) for row in initial]
    groups = []
    for band in (1, 2):
        steps = [(raw, *additions[raw]) for raw in sorted(visited) if (raw < split_id) == (band == 1)]
        ids = {raw for raw, _, _ in steps}
        seeds = {h: (original_clauses[h - 1] if h <= original else additions[h][0])
                 for _, _, hints in steps for h in hints if h not in ids}
        groups.append((seeds, steps))
    crossing = set(groups[1][0]) - set(range(1, original + 1))
    assert crossing and crossing <= {row[0] for row in groups[0][1]}

    out.mkdir(exist_ok=True)
    for band, (seeds, steps) in enumerate(groups, 1):
        name = f"SmokeBand{band}"
        exported = crossing if band == 1 else {endpoint}
        emit_band(out, name, "Euler.ParallelSmoke", header[2], seeds, steps, exported)
        print(f"{name}: {len(seeds)} seeds; {len(steps)} additions; "
              f"{sum(len(hints) for _, _, hints in steps)} hints; last raw ID {steps[-1][0]}")

    put(out, "SmokeCompose.lean", f'''import ParallelBandBridge
import C17Inputs09217
import SmokeBand1
import SmokeBand2

namespace Euler.ParallelSmoke
rup_link_band Euler.Batch.C17.core Euler.ParallelSmoke.SmokeBand1.localCore {original}
  (include_str "SmokeBand1.imports.lrat") (include_str "SmokeBand1.exports.lrat")
rup_link_band Euler.Batch.C17.core Euler.ParallelSmoke.SmokeBand2.localCore {original}
  (include_str "SmokeBand2.imports.lrat") (include_str "SmokeBand2.exports.lrat")
rup_publish_clause Euler.Batch.C17.core {endpoint} through{endpoint}
#check Euler.ParallelSmoke.through{endpoint}
#print axioms Euler.ParallelSmoke.through{endpoint}
end Euler.ParallelSmoke
''')
    print(f"{len(crossing)} crossing rows; exact-core endpoint {endpoint} is {live[endpoint]}")
    if not hybrid:
        return
    # The serial first band already contains the smoke endpoint. Give the new
    # proof a fresh internal ID so declaration checking cannot reuse that name.
    alias = 60000
    exports = (out / "SmokeBand2.exports.lrat").read_text()
    put(out, "SmokeHybrid.exports.lrat", f"{alias} " + exports.split(" ", 1)[1])
    put(out, "SmokeHybrid.lean", f'''import ParallelBandBridge
import C17KernelBand001
import SmokeBand2

namespace Euler.ParallelSmoke
rup_link_band Euler.Batch.C17.core Euler.ParallelSmoke.SmokeBand2.localCore {original}
  (include_str "SmokeBand2.imports.lrat") (include_str "SmokeHybrid.exports.lrat")
rup_publish_clause Euler.Batch.C17.core {alias} through{endpoint}Hybrid
#check Euler.ParallelSmoke.through{endpoint}Hybrid
#print axioms Euler.ParallelSmoke.through{endpoint}Hybrid
end Euler.ParallelSmoke
''')


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("core", type=Path)
    parser.add_argument("trace", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--hybrid", action="store_true", help="also stage the serial-to-local bridge test")
    args = parser.parse_args()
    stage(args.core, args.trace, args.out, args.hybrid)
