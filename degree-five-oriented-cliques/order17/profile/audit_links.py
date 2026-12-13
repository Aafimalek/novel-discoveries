"""Re-import a subset of linked proofs and audit contiguous ranges in Lean."""

import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile

from assemble_ledger import combine, COUNT
from collect_links import verify


def ranges(rows):
    start = None
    for i in range(COUNT + 1):
        if i in rows:
            if start is None:
                start = i
        elif start is not None:
            yield start, i
            start = None


def audit(dest, rows):
    if not rows or not rows <= set(range(COUNT)):
        raise ValueError("expected a nonempty subset of the 299 ledger indices")
    src = ["import Order17Indexed"]
    src.extend(f"import Order17Link{i}" for i in sorted(rows))
    src.extend(["", "open DegreeFiveOClique.Census", "set_option maxHeartbeats 4000000"])
    names = []
    for lo, hi in ranges(rows):
        name = f"checkedRange{lo}To{hi}"
        names.append(name)
        src.extend([f"theorem {name} : RefutedRange {lo} {hi} :=",
                    combine(lo, hi, False), f"#print axioms {name}"])
    paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(dest.resolve()), *paths]))
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp) / "CheckedRanges.lean"
        file.write_bytes(("\n".join(src) + "\n").encode())
        print(hashlib.sha256(file.read_bytes()).hexdigest(), file.name, flush=True)
        run = subprocess.run(["lean", "-j", "1", file.name], env=env, cwd=tmp,
                             stdout=subprocess.PIPE, text=True, encoding="utf-8")
        print(run.stdout, end="", flush=True)
        run.check_returncode()
        for name in names:
            expected = f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            if expected not in run.stdout.splitlines():
                raise ValueError(f"missing or unexpected audit for {name}")
    print("Audited", len(rows), "linked indices", sorted(rows), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dest", type=Path)
    parser.add_argument("indices", nargs="*", type=int,
                        help="local indices, defaults to all indices verified by collect_links")
    args = parser.parse_args()
    audit(args.dest, set(args.indices) if args.indices else verify(args.dest))
