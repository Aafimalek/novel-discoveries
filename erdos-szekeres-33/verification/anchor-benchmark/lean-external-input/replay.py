"""Rebuild the ES33 raw-file bridge against the pinned source closure."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile


ROOT = Path(__file__).resolve().parent
PROJECT = ROOT.parents[2]
PORTABLE = PROJECT / "verification/lean-end-to-end-internal-target-reduction/portable"
ARCHIVE = PORTABLE / "real-internal-cnf-source.tar.gz"
ARCHIVE_SHA = "d0404d49bf2831a5cdbf4aa7c7ced46e9d99a377f710ee9b2342ec5c768219fc"
TARGET_SHA = "7f79b4e0e4186450489292b4cf823b75b0d85e7c70cae14d4ab0fbbf61cccd95"
LEAN_REV = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
CORE = [
    "NumberedCNF",
    "EndpointGuardCore",
    "EndpointBaseAliases",
    "EndpointConcreteSpec",
    "LiteralFamilies",
    "ActualGoodRows",
    "CoverageInequalities",
    "ActualCoverage",
]
NEW = [
    "CanonicalDimacs", "FastNumbering", "TargetInput", "Certificate", "CertificateSmoke",
    "CubePartition", "CubeSmoke",
]
STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha256(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def packages_roots(package_dir, manifest):
    for pkg in json.loads(manifest.read_text(encoding="utf-8"))["packages"]:
        path = package_dir / pkg["name"]
        rev = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
        print(f"package {pkg['name']} {rev}", flush=True)
        if rev != pkg["rev"]:
            raise SystemExit(f"unexpected package revision for {path}")
        root = path / ".lake/build/lib/lean"
        if root.is_dir():
            yield root
        elif pkg["name"] != "Cli":
            raise SystemExit(f"missing pinned package objects in {root}")


def run(argv, *, env, cwd, expected=0, cap=240):
    command = [str(part) for part in argv]
    print(json.dumps(command), flush=True)
    result = subprocess.run(
        command, env=env, cwd=cwd, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, text=True, encoding="utf-8",
        errors="replace", timeout=cap, check=False,
    )
    print(result.stdout, end="", flush=True)
    for audit in re.findall(r"depends on axioms: \[([^\]]*)\]", result.stdout):
        if set(audit.split(", ")) - STD_AXIOMS:
            raise SystemExit(f"nonstandard axiom in {audit}")
    if result.returncode != expected:
        raise SystemExit(f"exit {result.returncode}, expected {expected}")
    return result.stdout


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", type=Path, required=True, help="absolute path to pinned Lean 4.36.0")
    p.add_argument("--out", type=Path, required=True, help="fresh overlay directory")
    p.add_argument("--mathlib-packages", type=Path, help="pinned compiled packages for the full geometry leg")
    p.add_argument("--cnf", type=Path, help="exact upstream target; also exercises rejection of an altered copy")
    p.add_argument("--lrat", type=Path, help="optional LRAT proof for this target")
    p.add_argument("--cube-dir", type=Path, help="optional directory of four externally staged cubes")
    p.add_argument("--control-cnf", type=Path, help="optional DIMACS file for LRAT calibration")
    p.add_argument("--control-lrat", type=Path, help="optional LRAT proof for the calibration formula")
    args = p.parse_args()
    if args.lrat and not args.cnf:
        p.error("--lrat requires --cnf")
    if args.cube_dir and not args.cnf:
        p.error("--cube-dir requires --cnf")
    if bool(args.control_cnf) != bool(args.control_lrat):
        p.error("--control-cnf and --control-lrat must be supplied together")
    lean, out = args.lean.resolve(), args.out.resolve()
    out.mkdir()
    print(f"lean executable sha256 {sha256(lean)}", flush=True)
    version = run([lean, "--version"], env=os.environ, cwd=out)
    if f"commit {LEAN_REV}" not in version:
        raise SystemExit("unexpected Lean revision")
    print(f"source archive sha256 {sha256(ARCHIVE)}", flush=True)
    if sha256(ARCHIVE) != ARCHIVE_SHA:
        raise SystemExit("source archive does not match the pinned SHA-256")
    with tarfile.open(ARCHIVE) as archive:
        archive.extractall(out, filter="data")
    objects = out / "objects"
    objects.mkdir()
    temp = out / "tmp"
    temp.mkdir()
    roots = [objects]
    historical = CORE
    if args.mathlib_packages:
        roots.extend(packages_roots(args.mathlib_packages.resolve(), PROJECT / "lean/lake-manifest.json"))
        historical = (out / "build-order.txt").read_text().splitlines()
    env = os.environ | {
        "LEAN_PATH": os.pathsep.join(map(str, roots)),
        "TMPDIR": str(temp), "TEMP": str(temp), "TMP": str(temp),
    }
    opts = [lean, "-j1", "-M2250", "-DwarningAsError=true"]

    def build(root, module):
        rel = Path(module.replace(".", "/"))
        source = (root / rel).with_suffix(".lean")
        obj = (objects / rel).with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        print(f"source {module} sha256 {sha256(source)}", flush=True)
        run([*opts, f"--root={root}", "-o", obj, source], env=env, cwd=root)

    for module in historical:
        build(out / "src", module)
    for module in NEW:
        build(ROOT, module)
    if args.mathlib_packages:
        build(ROOT, "TargetReduction")
        build(ROOT, "CubeTargetReduction")
    if args.control_cnf:
        cnf, proof = args.control_cnf.resolve(), args.control_lrat.resolve()
        print(f"calibration DIMACS {cnf} sha256 {sha256(cnf)}", flush=True)
        print(f"calibration LRAT {proof} sha256 {sha256(proof)}", flush=True)
        run([*opts, "--run", ROOT / "VerifyControl.lean", cnf, proof], env=env, cwd=ROOT)
    if args.cnf:
        cnf = args.cnf.resolve()
        print(f"solver input {cnf} sha256 {sha256(cnf)}", flush=True)
        if sha256(cnf) != TARGET_SHA:
            raise SystemExit("solver input differs from the pinned upstream target")
        run([*opts, "--run", ROOT / "VerifyInput.lean", cnf], env=env, cwd=ROOT)
        bad = out / "changed-first-literal.cnf"
        src = cnf.read_bytes()
        first_row = src.index(b"\n") + 1
        if not src[first_row:].startswith(b"4961 0\n"):
            raise SystemExit("unexpected first row in target")
        bad.write_bytes(src[:first_row] + b"4962" + src[first_row + 4:])
        print(f"validly formatted wrong input sha256 {sha256(bad)}", flush=True)
        run([*opts, "--run", ROOT / "VerifyInput.lean", bad], env=env, cwd=ROOT, expected=1)
        if args.lrat:
            proof = args.lrat.resolve()
            print(f"LRAT proof {proof} sha256 {sha256(proof)}", flush=True)
            run([*opts, "--run", ROOT / "VerifyCertificate.lean", cnf, proof], env=env, cwd=ROOT)
        if args.cube_dir:
            cubes = [args.cube_dir.resolve() / f"cube-{i}.cnf" for i in range(4)]
            for cube in cubes:
                print(f"derived input {cube.name} sha256 {sha256(cube)}", flush=True)
            run([*opts, "--run", ROOT / "VerifyCubeInputs.lean", cnf, *cubes], env=env, cwd=ROOT)
            run([*opts, "--run", ROOT / "VerifyCubeInputs.lean", cnf, cubes[1], cubes[0],
                 *cubes[2:]], env=env, cwd=ROOT, expected=1)


if __name__ == "__main__":
    main()
