#!/usr/bin/env python3
"""Check the Lean quartet reduction against the audited ES33 source closure."""
import argparse
from pathlib import Path
import os
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from replay import ARCHIVE, ARCHIVE_SHA, LEAN_REV, PROJECT, packages_roots, run, sha256


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--objects", type=Path, required=True,
                        help="objects from the preceding strict bridge replay")
    parser.add_argument("--mathlib-packages", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--target", type=Path)
    parser.add_argument("--cubes", type=Path)
    args = parser.parse_args()
    if (args.target is None) != (args.cubes is None):
        parser.error("--target and --cubes must be supplied together")

    src = Path(__file__).resolve().parent
    out = args.out.resolve()
    out.mkdir()
    lean = args.lean.resolve()
    print(f"Lean SHA-256 {sha256(lean)}", flush=True)
    if LEAN_REV not in run([lean, "--version"], cwd=src, env=os.environ):
        raise SystemExit("wrong Lean revision")
    if sha256(ARCHIVE) != ARCHIVE_SHA:
        raise SystemExit("wrong source closure archive")
    print(f"Source closure SHA-256 {ARCHIVE_SHA}", flush=True)
    packages = packages_roots(args.mathlib_packages.resolve(), PROJECT / "lean/lake-manifest.json")
    objects = args.objects.resolve()
    print(f"TargetReduction.olean SHA-256 {sha256(objects / 'TargetReduction.olean')}", flush=True)
    roots = [out, objects, *packages]
    env = os.environ | {"LEAN_PATH": os.pathsep.join(map(str, roots))}
    opts = [lean, "-j1", "-M2450", "-DwarningAsError=true", f"--root={src}"]
    theorem = src / "QuartetReduction.lean"
    print(f"Source SHA-256 {sha256(theorem)}", flush=True)
    checked = run([*opts, "-o", out / "QuartetReduction.olean", theorem], cwd=src, env=env)
    passed = set(re.findall(r"'ES33\.ExternalInput\.([A-Za-z0-9_]+)' depends on axioms:", checked))
    expected = {"quartetAllowed_of_satisfies", "parent_unsat_of_quartet", "checkQuartetPacket_sound",
                "parsed_quartet_unsat_of_checked", "es33_of_parsed_target32_quartet_lrats"}
    if passed != expected:
        raise SystemExit("missing quartet axiom audits")
    if args.target:
        cubes = args.cubes.resolve()
        target = args.target.resolve()
        proof = cubes / "cube-0010.lrat"
        derived = cubes / "cube-0010.cnf"
        source = src / "VerifyQuartetExclusion.lean"
        for path in (target, derived, proof, source):
            print(f"{path.name} SHA-256 {sha256(path)}", flush=True)
        run([*opts, "--run", source, target, derived, proof], cwd=src, env=env)


if __name__ == "__main__":
    main()
