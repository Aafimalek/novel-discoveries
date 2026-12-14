"""Assemble the 299 linked Lean modules and audit the resulting upper bound.

Supply the common build directory used for the indexed proofs. Run with
lake env. The optional --test mode checks only the form of the assembly
on explicit hypotheses, and never exports an upper bound.
"""

import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile

COUNT = 299


def combine(lo, hi, test):
    if hi == lo + 1:
        leaf = f"(h {lo} (by decide))" if test else f"Trace{lo}.refuted"
        return f"(Refuted.single {leaf})"
    mid = (lo + hi) // 2
    return f"(RefutedRange.join\n{combine(lo, mid, test)}\n{combine(mid, hi, test)})"


def source(test):
    imports = ["import Order17Indexed", "import Lower"]
    if not test:
        imports.extend(f"import Order17Link{i}" for i in range(COUNT))
    name = "assembly_test" if test else "upper16"
    premise = " (h : ∀ i, i < 299 → Refuted i)" if test else ""
    suffix = "_test" if test else ""
    bound = name + (" h" if test else "")
    proof = combine(0, COUNT, test).replace("\n", "\n    ")
    return "\n".join(imports) + f"""

namespace DegreeFiveOClique
open Census

set_option maxHeartbeats 4000000 in
theorem {name}{premise}
    {{V : Type*}} [Fintype V] [DecidableEq V] (A : V → V → Bool)
    (hc : Oclique A) (hd : ∀ v, inD A v + outD A v ≤ 5) :
    Fintype.card V ≤ 16 := by
  have allRows : RefutedRange 0 299 :=
    {proof}
  exact bound_of_ledger_unsat allRows.ledger_unsat A hc hd

theorem no_order17{suffix}{premise}
    {{V : Type*}} [Fintype V] [DecidableEq V] (A : V → V → Bool)
    (hc : Oclique A) (hd : ∀ v, inD A v + outD A v ≤ 5) :
    Fintype.card V ≠ 17 := by
  have le := {bound} A hc hd
  omega

theorem maximum16{suffix}{premise} :
    IsGreatest {{n : ℕ | ∃ A : Fin n → Fin n → Bool,
      Oclique A ∧ ∀ v, inD A v + outD A v ≤ 5}} 16 := by
  refine ⟨⟨A16, known_lower16⟩, ?_⟩
  rintro n ⟨A, hc, hd⟩
  simpa using {bound} A hc hd

#check DegreeFiveOClique.{name}
#check DegreeFiveOClique.no_order17{suffix}
#check DegreeFiveOClique.maximum16{suffix}
set_option maxHeartbeats 0 in
#print axioms DegreeFiveOClique.{name}

end DegreeFiveOClique
"""


def run(dest, test):
    dest = dest.resolve()
    if not test:
        absent = [i for i in range(COUNT) if not (dest / f"Order17Link{i}.olean").is_file()]
        if absent:
            raise SystemExit(f"Missing {len(absent)} linked Lean modules at indices {absent}")
    stem = "Order17AssemblyTest" if test else "Upper16"
    name = "assembly_test" if test else "upper16"
    src = dest / f"{stem}.lean"
    src.write_bytes(source(test).encode())
    print(hashlib.sha256(src.read_bytes()).hexdigest(), src.name, flush=True)
    paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(dest), *paths]))
    result = subprocess.run(["lean", "-j", "1", "-o", f"{stem}.olean", src.name],
                            env=env, cwd=dest, stdout=subprocess.PIPE, text=True)
    print(result.stdout, end="")
    result.check_returncode()
    expected = f"'DegreeFiveOClique.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if "declaration uses 'sorry'" in result.stdout or expected not in result.stdout.splitlines():
        raise ValueError(f"unexpected axiom audit for {name}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--build", type=Path, help="directory containing all linked modules")
    group.add_argument("--test", action="store_true", help="check conditional assembly only")
    args = parser.parse_args()
    if args.test:
        with tempfile.TemporaryDirectory() as directory:
            run(Path(directory), True)
    else:
        run(args.build, False)
