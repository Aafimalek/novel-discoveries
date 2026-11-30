#!/usr/bin/env python3
"""Check the reflection-canonical quartet theorem on top of the bridge objects.

Builds, into a fresh --out directory and in this order, QuartetReduction,
OrientationRank (from ../../../lean-generic-orientation-id-formula) and
QuartetReflection, each with one worker, -M2450 and warnings as errors.
--objects is the object directory of the strict raw-file bridge replay
(../replay.py with --mathlib-packages); its TargetReduction.olean hash is printed.
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from replay import ARCHIVE, ARCHIVE_SHA, LEAN_REV, PROJECT, STD_AXIOMS, packages_roots, sha256


def run(argv, *, env, cwd, cap=900):
    """Like replay.run, but axiom lists wrapped over several lines are parsed."""
    command = [str(part) for part in argv]
    print(json.dumps(command), flush=True)
    result = subprocess.run(command, env=env, cwd=cwd, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, encoding="utf-8",
                            errors="replace", timeout=cap, check=False)
    print(result.stdout, end="", flush=True)
    for audit in re.findall(r"depends on axioms: \[([^\]]*)\]", result.stdout):
        if set(re.split(r",\s*", audit.strip())) - STD_AXIOMS:
            raise SystemExit(f"nonstandard axiom in {audit}")
    if result.returncode != 0:
        raise SystemExit(f"exit {result.returncode}")
    return result.stdout

RANK_SHA = "a6c5560b583219fa8b7b2c72ae74057013a12884ee4f23ad7453aaca7408c116"
EXPECTED = {
    "QuartetReduction": {"quartetAllowed_of_satisfies", "parent_unsat_of_quartet",
                         "checkQuartetPacket_sound", "parsed_quartet_unsat_of_checked",
                         "es33_of_parsed_target32_quartet_lrats"},
    "QuartetReflection": {"quartetCanonical_exact", "compile_model", "model_sign",
                          "witness_model", "witness_cube", "reflected_quartet",
                          "es33_of_parsed_target32_canonical_quartet_lrats"},
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--objects", type=Path, required=True)
    parser.add_argument("--mathlib-packages", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    src = Path(__file__).resolve().parent
    rank_dir = PROJECT / "verification/lean-generic-orientation-id-formula"
    out = args.out.resolve()
    out.mkdir()
    lean = args.lean.resolve()
    print(f"Lean SHA-256 {sha256(lean)}", flush=True)
    if LEAN_REV not in run([lean, "--version"], cwd=src, env=os.environ):
        raise SystemExit("wrong Lean revision")
    if sha256(ARCHIVE) != ARCHIVE_SHA:
        raise SystemExit("wrong source closure archive")
    print(f"Source closure SHA-256 {ARCHIVE_SHA}", flush=True)
    packages = list(packages_roots(args.mathlib_packages.resolve(), PROJECT / "lean/lake-manifest.json"))
    objects = args.objects.resolve()
    print(f"TargetReduction.olean SHA-256 {sha256(objects / 'TargetReduction.olean')}", flush=True)
    env = os.environ | {"LEAN_PATH": os.pathsep.join(map(str, [out, objects, *packages]))}
    for root, name in ((src, "QuartetReduction"), (rank_dir, "OrientationRank"),
                       (src, "QuartetReflection")):
        source = root / f"{name}.lean"
        digest = sha256(source)
        print(f"{name}.lean SHA-256 {digest}", flush=True)
        if name == "OrientationRank" and digest != RANK_SHA:
            raise SystemExit("unexpected OrientationRank source")
        opts = [lean, "-j1", "-M2450", "-DwarningAsError=true", f"--root={root}"]
        checked = run([*opts, "-o", out / f"{name}.olean", source], cwd=root, env=env, cap=900)
        print(f"{name}.olean SHA-256 {sha256(out / f'{name}.olean')}", flush=True)
        if name in EXPECTED:
            passed = set(re.findall(r"'ES33\.ExternalInput\.([A-Za-z0-9_]+)' depends on axioms:", checked))
            if passed != EXPECTED[name]:
                raise SystemExit(f"missing axiom audits in {name}: {EXPECTED[name] - passed}")
    print("all three modules checked; axiom audits are standard", flush=True)


if __name__ == "__main__":
    main()
