#!/usr/bin/env python3
"""Stage two kernel replays of the 580 ordered hints from the exact LRAT."""

import argparse
import hashlib
import json
from pathlib import Path


META_SHA = "5fd64d7e500e816da30fb273dc95b5045408c2603270f42dcfd055416de15a06"


def line(values):
    return " ".join(map(str, values)) + "\n"


def array(values):
    return "#[" + ", ".join(map(str, values)) + "]"


def lean_clause(integers):
    return "[" + ", ".join(
        f"Sat.Literal.{'pos' if value > 0 else 'neg'} {abs(value) - 1}" for value in integers
    ) + "]"


def split_bridge(units, target):
    shards = []

    def tree(lo, hi):
        if hi - lo == 1:
            unit = units[lo]
            formula = f"Sat.Fmla.one {lean_clause(unit['clause'])}"
            proof = f"singleSat (ready {unit['earlier_slot']} (by decide) v hv)"
            return formula, proof
        mid = (lo + hi) // 2
        left, left_proof = tree(lo, mid)
        right, right_proof = tree(mid, hi)
        formula = f"Sat.Fmla.and ({left}) ({right})"
        if hi - lo > 40:
            name = f"sat{lo}_{hi}"
            shards.append(f"""private theorem {name} (base : Sat.Fmla) (v : Sat.Valuation)
    (ready : GoodBelow base rowAt 9452) (hv : v.satisfies_fmla base) :
    v.satisfies_fmla ({formula}) :=
  andSat ({left_proof}) ({right_proof})
""")
            return formula, f"{name} base v ready hv"
        return formula, f"andSat ({left_proof}) ({right_proof})"

    _, proof = tree(0, len(units))
    return """import C14GlobalDirectory
import EulerC14IndexedDraft
import C14Archive11673Local

namespace Euler.C14.Production
open Euler.C14.IndexedDraft

set_option maxHeartbeats 0
set_option maxRecDepth 18000

private theorem singleSat {v : Sat.Valuation} {c : Sat.Clause} (h : v.satisfies c) :
    v.satisfies_fmla (Sat.Fmla.one c) := by
  refine ⟨?_⟩
  intro d hd
  change d ∈ [c] at hd
  rcases List.mem_singleton.mp hd with rfl
  exact h

private theorem andSat {v : Sat.Valuation} {a b : Sat.Fmla}
    (ha : v.satisfies_fmla a) (hb : v.satisfies_fmla b) :
    v.satisfies_fmla (Sat.Fmla.and a b) :=
  ⟨fun d hd => (List.mem_append.mp hd).elim (ha.1 d) (hb.1 d)⟩

""" + "\n".join(shards) + f"""
theorem archived11673Split (base : Sat.Fmla) : Slice base rowAt 9452 9453 := by
  apply extend
  intro ready v hv
  have hp : v.satisfies_fmla archive11673_from580.cnf := {proof}
  change v.satisfies {lean_clause(target)}
  exact archive11673_from580 v hp

#print axioms Euler.C14.Production.archived11673Split
end Euler.C14.Production
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("meta", type=Path, help="row11673.json from the hash-guarded renderer")
    parser.add_argument("out", type=Path, help="directory that does not yet exist")
    args = parser.parse_args()
    data = args.meta.read_bytes()
    if hashlib.sha256(data).hexdigest() != META_SHA:
        raise SystemExit("unexpected row metadata hash")
    meta = json.loads(data)
    units = meta["units"]
    if len(units) != 580 or any(unit["earlier_slot"] >= 9452 for unit in units):
        raise SystemExit("unexpected hint count or a non-past slot")

    cnf = "p cnf 10646 580\n" + "".join(line(unit["clause"] + [0]) for unit in units)
    trace = line([581] + meta["target_literals"] + [0] + list(range(1, 581)) + [0])
    hint_data = ",\n".join(f"  ({unit['earlier_slot']}, {array(unit['clause'])})" for unit in units)
    source = f"""import C14GlobalDriverDraft

namespace Euler.C14.Production

open Euler.C14.IndexedDraft

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

global_rup archived11673 9452 #[(11673, 9452, {array(meta["target_literals"])}, #[
{hint_data}
])]
#print axioms Euler.C14.Production.archived11673

end Euler.C14.Production
"""
    args.out.mkdir()
    for name, content in (("archived-row.cnf", cnf), ("archived-row.lrat", trace),
                          ("C14Archive11673.lean", source),
                          ("C14Archive11673Split.lean", split_bridge(units, meta["target_literals"]))):
        data = content.encode("utf-8")
        (args.out / name).write_bytes(data)
        print(f"{hashlib.sha256(data).hexdigest()} {name}")


if __name__ == "__main__":
    main()
