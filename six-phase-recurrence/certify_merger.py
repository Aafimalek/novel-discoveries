"""Generate concrete reachability certificates and submit every implication to Lean's kernel."""

from pathlib import Path
import subprocess
import sys

ANCHOR = 3001
END = 115224
# Dense early layers take short jumps. Sparse late layers allow longer ones.
CHECKPOINTS = [ANCHOR, 3017, 3065, 3201, 3501, 4001, 5001, 8001, 13001]
CHECKPOINTS += list(range(15001, END, 2000)) + [END]


def update(index, x):
    return x + index if x % 2 else abs(x - index) // 2


def leaves(values):
    runs = []
    for x in sorted(values):
        if runs and x == sum(runs[-1]):
            lo, width = runs[-1]
            runs[-1] = lo, width + 1
        else:
            runs.append((x, 1))
    return runs


def tree(runs):
    if len(runs) == 1:
        lo, width = runs[0]
        return f"(.interval {lo} {width})"
    mid = len(runs) // 2
    return f"(.fork {runs[mid][0]} {tree(runs[:mid])} {tree(runs[mid:])})"


def generate():
    states = set(range(6 * ANCHOR + 2))
    layers = [leaves(states)]
    stops = set(CHECKPOINTS)
    for n in range(ANCHOR + 1, END + 1):
        states = {update(n, x) for x in states}
        if n in stops:
            layers.append(leaves(states))
    if states != {38406}:
        raise ValueError(states)

    lines = ["import Capture", "namespace SixPhase.Certified", "set_option maxRecDepth 50000",
             "set_option maxHeartbeats 0"]
    steps = []
    for i, runs in enumerate(layers):
        if i:
            lines.append(f"private def b{i} : Box := {tree(runs)}")
    for i, (start, stop) in enumerate(zip(CHECKPOINTS, CHECKPOINTS[1:])):
        predicate = f"(fun x => b{i+1}.has (jump {start} x {stop-start}))"
        # Split the large initial interval into small kernel reductions.
        if i == 0:
            chunks = [(lo, min(128, 6*ANCHOR+2-lo)) for lo in range(0, 6*ANCHOR+2, 128)]
            lines.append(f"private def initial : Box := {tree(chunks)}")
            # Each branch selects the exact subinterval containing its input.
            lines.append("private theorem initial_has (x : Nat) (lo : 0 ≤ x) "
                         f"(hi : x < {6*ANCHOR+2}) : initial.has x = true := by")
            lines.append("  exact Box.covered (lo := 0) "
                         f"(hi := {6*ANCHOR+2}) (by decide +kernel) lo hi")
            source = "initial"
        else:
            source = f"b{i}"
        # Each Boolean leaf is checked separately to keep kernel reductions bounded.
        if i == 0:
            for j, (lo, width) in enumerate(chunks):
                lines.append(f"private theorem c{j} : (Box.interval {lo} {width}).check "
                             f"{predicate} = true := by decide +kernel")
            lines.append(f"private theorem t0 : initial.check {predicate} = true := by")
            lines.append("  unfold initial; simp only [Box.check_fork, " +
                         ", ".join(f"c{j}" for j in range(len(chunks))) + ", Bool.and_self]")
        else:
            lines.append(f"private theorem t{i} : {source}.check {predicate} = true := by decide +kernel")
        steps.append(f"  have h{i+1} : b{i+1}.has (orbit s {stop-1}) = true := move "
                     f"(n := {start-1}) (d := {stop-start}) t{i} h{i}")

    lines += ["private theorem captured (s : Nat) (hs : orbit s 3000 ≤ 18007) :",
              "    orbit s 115223 = a 115224 := by",
              "  have h0 : initial.has (orbit s 3000) = true := initial_has _ (by omega) (by omega)",
              *steps,
              f"  have last := h{len(layers)-1}",
              f"  change decide (38406 ≤ orbit s 115223 ∧ orbit s 115223 < 38406+1) = true at last",
              "  have result := of_decide_eq_true last",
              "  have canonical : a 115224 = 38406 := start_phase 19203",
              "  omega",
              "theorem reset_1000 : reset 1000 112223 := by",
              "  intro y hy",
              "  obtain ⟨s, _, eq⟩ := liftValue 2999 y",
              "  change orbit s 3000 = y at eq",
              "  have hit := captured s (by rw [eq]; exact hy)",
              "  have path := advance s 3000 112223",
              "  rw [eq] at path",
              "  exact path.symm.trans hit",
              "theorem seeds_through_two_pow_1000 (s : Nat) (hs : s ≤ 2^1000) :",
              "    orbit s 115223 = a 115224 :=",
              "  merge_by_reset (j := 1000) (d := 112223) (s := s) reset_1000 hs",
              "end SixPhase.Certified",
              "#print axioms SixPhase.Certified.reset_1000",
              "#print axioms SixPhase.Certified.seeds_through_two_pow_1000"]
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    project = Path(__file__).resolve().parent
    dest = project / "certificates" / "MergerCertificate.lean"
    source = generate()
    if "--write" in sys.argv:
        dest.parent.mkdir(exist_ok=True)
        dest.write_bytes(source.encode("utf-8"))
    else:
        if dest.read_text(encoding="utf-8") != source:
            raise ValueError("Certificate differs from the regenerated transition tables")
        subprocess.run(["lake", "env", "lean", "-j", "1", str(dest)], cwd=project, check=True)
