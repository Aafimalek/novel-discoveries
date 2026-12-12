"""Exercise the sparse transfer on a complete raw unit proof.

The standalone regression checks the core and its ordered premises in Lean.
For the graph compiler the generated theorem states the exact remaining
occurrence check as a premise. It does not discharge that premise.
"""

import hashlib
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "order17" / d) for d in ("close", "leanbatch", "leanpass/evidence", ".")]
from cases import cases
from check_raw_units import dimacs
from rawcnf import encode
from replay_up import propagate
from solve import make
from trim_unit import dependencies


def prepare_unit(dest, side, idx):
    n, formula = encode(make(side, list(cases(side))[idx], 1))
    history = propagate(formula)
    if history is None:
        raise ValueError(f"unit propagation did not refute {(side, idx)}")
    hints = dependencies(formula, history)
    ids = sorted(hints)
    local = {i: j for j, i in enumerate(ids, 1)}
    core = [formula[i - 1] for i in ids]
    empty = len(ids) + 1
    proof = [empty, 0, *(local[i] for i in hints), 0]
    data = {"raw.cnf": dimacs(n, formula), "core.cnf": dimacs(n, core),
            "ids.txt": "\n".join(map(str, ids)).encode(),
            "core.lrat": (" ".join(map(str, proof)) + "\n").encode()}
    for name, payload in data.items():
        (dest / name).write_bytes(payload)
        print(f"{hashlib.sha256(payload).hexdigest()}  {name}", flush=True)

    return core, ids, empty


def generate(dest):
    core, ids, empty = prepare_unit(dest, 1, 1)

    def clause(c):
        return "[" + ", ".join(f"({abs(v)-1}, {str(v > 0).lower()})" for v in c) + "]"

    explicit = ",\n".join(map(clause, core))
    lean = f'''import Order17Support
import Order17BaseCNF

open DegreeFiveOClique.Order17Replay DegreeFiveOClique.Census
set_option maxRecDepth 100000
set_option maxHeartbeats 0

factored_order17_raw supportTest 1
  (include_str "core.cnf") (include_str "core.lrat")
  (include_str "raw.cnf") (include_str "ids.txt")

def premises : Std.Sat.CNF Nat := [
{explicit}]

theorem supportCompact : premises.Unsat :=
  FormulaTree.checked_unsat (indices := List.range {len(ids)})
    (rup_step% supportTest {empty}) (by decide +kernel)

example : checkOccurrences premises (List.range {len(ids)-1}) supportTest.cnf.support.cnf = false :=
  by decide +kernel
example : checkOccurrences premises ({len(ids)} :: (List.range {len(ids)}).tail)
    supportTest.cnf.support.cnf = false := by decide +kernel

def positions : List Nat := {[i - 1 for i in ids]}

theorem supportConditional
    (h : checkOccurrences (baseCNF 1 table1[1]) positions supportTest.cnf.support.cnf = true) :
    (baseCNF 1 table1[1]).Unsat :=
  FormulaTree.checked_unsat (rup_step% supportTest {empty}) h

#print axioms supportCompact
#print axioms supportConditional
'''
    source = dest / "SupportTest.lean"
    source.write_bytes(lean.encode())
    return source


def main():
    with TemporaryDirectory() as tmp:
        src = generate(Path(tmp))
        run = subprocess.run(["lean", "-j", "1", str(src)], cwd=ROOT,
                             stdout=subprocess.PIPE, text=True)
        print(run.stdout, end="")
        run.check_returncode()
        expected = {"supportCompact": "[propext, Quot.sound]",
                    "supportConditional": "[propext, Classical.choice, Quot.sound]"}
        for name, axioms in expected.items():
            if f"'{name}' depends on axioms: {axioms}" not in run.stdout.splitlines():
                raise ValueError(f"unexpected axiom audit for {name}")


if __name__ == "__main__":
    main()
