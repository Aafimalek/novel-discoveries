#!/usr/bin/env python3
"""Build and audit the weighted-anchor modules in a fresh directory."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
CORE = HERE.parent / "joint-rank-pooling/lean-antitone-core"
SOURCES = (
    (CORE / "JointCapDraft.lean", "dfd7e7e3be47c1929615cfc76298cdd1c35ecddc6496fafe3b3373f6ce8a964d"),
    (CORE / "AntitonePrefixDraft.lean", "082243aff54214e7725b38ee9eaa427f97e6e07bb7b429776b410782b124697a"),
    (HERE / "WeightedClipping.lean", "9ce5b967ab0d6e68ce3311fab1765311b3c828ab65c61069bb8c233a925a7dbd"),
    (HERE / "WeightedAntitone.lean", "7ec0e2047e17e8ac3396aec234282fbda1bf84018cf3d13053504d08d651f29e"),
    (HERE / "WeightedGap.lean", "19e4885541d739c91ea667925f11a9a339b85e93d8ee3c919bf99b8036f286ae"),
)
LEAN = ("lean", "+leanprover/lean4:v4.36.0")
COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
THEOREMS = {
    "clip_scale",
    "weighted_deficit_optimum",
    "weighted_deficit_attained",
    "weighted_anchor_budget",
    "weighted_anchor_clipping",
    "weighted_capped_sum",
    "weighted_anchor_prefix_counts",
    "fiberCount_le",
    "weighted_gap_impossible",
    "weighted_fiber_gap_impossible",
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fresh_directory", type=Path)
    args = parser.parse_args()
    build = args.fresh_directory.resolve()
    build.mkdir(parents=True)
    env = {**os.environ, "LEAN_PATH": str(build)}
    version = subprocess.check_output([*LEAN, "--version"], text=True)
    if f"commit {COMMIT}," not in version:
        raise ValueError(version)
    print(version, end="", flush=True)
    audited = set()
    for path, checksum in SOURCES:
        source = path.read_bytes().replace(b"\r\n", b"\n")
        if sha256(source).hexdigest() != checksum:
            raise ValueError(f"unexpected source SHA-256 for {path}")
        (build / path.name).write_bytes(source)
        result = subprocess.run(
            [*LEAN, "-j1", "-M650", "-DwarningAsError=true", "-o",
             f"{path.stem}.olean", path.name],
            cwd=build, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        for name, axiom_list in re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]", result.stdout):
            axioms = set(axiom_list.split(", "))
            if not axioms <= {"propext", "Quot.sound"}:
                raise ValueError(f"{name} has unexpected axioms {axioms}")
            if name.startswith("WidthThree.WeightedLowAnchors."):
                audited.add(name.rsplit(".", 1)[1])
    if audited != THEOREMS:
        raise ValueError(f"unexpected audited theorem list {audited}")
    print(f"Clean build exit 0. All {len(THEOREMS)} weighted-anchor axiom audits passed.")


if __name__ == "__main__":
    main()
