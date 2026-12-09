"""Emit FiniteBase.lean: Optima b (g0 b) for every 4 <= b <= 496.

It imports the kernel-checked witnesses both4..both496 (FiniteSmall,
FiniteSparse, PackedBatch and the generated modules Case61..Case496) and
proves that their literal thresholds equal the closed-form g0 b.
"""
import csv
import sys
from pathlib import Path


def tree(lo, hi, indent):
    pad = " " * indent
    if lo == hi:
        return [f"{pad}obtain rfl : b = {lo} := by omega", f"{pad}exact base{lo}"]
    mid = (lo + hi) // 2
    return ([f"{pad}by_cases h{lo}_{hi} : b ≤ {mid}", f"{pad}· skip"]
            + tree(lo, mid, indent + 2)
            + [f"{pad}· skip"] + tree(mid + 1, hi, indent + 2))


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    with Path(__file__).with_name("certificates.csv").open(newline="") as f:
        g = {int(r["b"]): int(r["g"]) for r in csv.DictReader(f)}
    out = ["import FiniteSmall", "import FiniteSparse", "import PackedBatch"]
    out += [f"import Case{b}" for b in range(61, 497)]
    out += ["import Uniform", "", "namespace Golomb", "",
            "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", ""]
    for b in range(4, 497):
        out += [f"theorem base{b} : Optima {b} (g0 {b}) := by",
                f"  rw [show g0 {b} = {g[b]} by decide]",
                f"  exact both{b}", ""]
    out += ["/-- Both parts of Problem 4 for every 4 ≤ b ≤ 496, by kernel-checked witnesses. -/",
            "theorem finiteBase (b : Nat) (lo : 4 ≤ b) (hi : b ≤ 496) : Optima b (g0 b) := by"]
    out += tree(4, 496, 2)
    out += ["", "#print axioms finiteBase", "", "end Golomb"]
    print("\n".join(out))


if __name__ == "__main__":
    main()
