"""Verify the archived Lean input, optionally rebuilding the local closure."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess


PAPER = Path(__file__).resolve().parent
TRACK = PAPER.parent
TARGET = "FranklExcludeThirteenStars"
ARCHIVE = "e2ee55d790778fe261480552c915b08ca0701bab"
LEAN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
AUDIT = TRACK / "logs" / f"{TARGET}.log"
THEOREMS = ["one_isolate_excludes_thirteen_sources",
            "one_isolate_nonzero_sources_ge_fourteen"]
AXIOM_LINES = [
    f"'FranklForcingFiber.{name}' depends on axioms: "
    "[propext, Classical.choice, Quot.sound]"
    for name in THEOREMS
]


def clean_bytes(path):
    return path.read_bytes().replace(b"\r\n", b"\n")


def verify_archive():
    root = TRACK.parent
    manifest = PAPER / "one-isolate-lean-source-sha256.txt"
    sources = {}
    forbidden = rb"\b(sorry|admit|native_decide|implemented_by)\b|^\s*(private\s+)?axiom\s"
    for line in manifest.read_text(encoding="utf-8").splitlines():
        digest, name = line.split()
        path = TRACK / "lean" / name
        source = clean_bytes(path)
        old_path = path.relative_to(root).as_posix()
        archived = subprocess.check_output(["git", "show", f"{ARCHIVE}:{old_path}"], cwd=root)
        if hashlib.sha256(source).hexdigest() != digest or source != archived:
            raise SystemExit(f"Source pin mismatch: {name}")
        if re.search(forbidden, source, re.MULTILINE):
            raise SystemExit(f"Disallowed Lean source token: {name}")
        modules = re.findall(rb"^import (\S+)$", source, re.MULTILINE)
        predecessors = {mod.decode() for mod in modules if not mod.startswith(b"Mathlib.")}
        if not predecessors <= sources.keys():
            raise SystemExit(f"Missing predecessor for {name}: {predecessors - sources.keys()}")
        sources[path.stem] = source
    if len(sources) != 37 or next(reversed(sources)) != TARGET:
        raise SystemExit("Expected 37 modules ending with the final theorem")
    archived_audit = subprocess.check_output(
        ["git", "show", f"{ARCHIVE}:{AUDIT.relative_to(root).as_posix()}"], cwd=root
    )
    if clean_bytes(AUDIT) != archived_audit:
        raise SystemExit("Archived audit transcript mismatch")
    if archived_audit.decode().splitlines() != AXIOM_LINES:
        raise SystemExit("Archived audit contains an unexpected declaration or axiom")
    print(f"Verified {len(sources)} local Lean modules byte-for-byte at {ARCHIVE}.")
    print(f"Archived Lean transcript SHA-256: {hashlib.sha256(archived_audit).hexdigest()}")
    print(*AXIOM_LINES, sep="\n")
    return sources


def rebuild(sources, build_dir, mathlib):
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if f"commit {LEAN}" not in version or not re.search(r"\bversion 4\.36\.0\b", version):
        raise SystemExit(f"Unexpected Lean version: {version}")
    revision = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=mathlib, text=True
    ).strip()
    if revision != MATHLIB:
        raise SystemExit(f"Unexpected Mathlib commit: {revision}")
    environment = os.environ.copy()
    if not environment.get("LEAN_PATH"):
        raise SystemExit("Use lake env from the pinned Mathlib project.")
    print(version)
    print(f"Mathlib commit: {revision}")
    build_dir = build_dir.resolve()
    build_dir.mkdir(parents=True, exist_ok=False)
    stage = build_dir / "source"
    output = build_dir / "olean"
    stage.mkdir()
    output.mkdir()
    environment["LEAN_PATH"] = str(output) + os.pathsep + environment["LEAN_PATH"]
    for module, source in sources.items():
        path = stage / f"{module}.lean"
        path.write_bytes(source)
        print(f"lean -j1 -M2450 -DwarningAsError=true {module}.lean", flush=True)
        command = ["lean", "-j1", "-M2450", "-DwarningAsError=true",
                   f"--root={stage}", "-o", str(output / f"{module}.olean"), str(path)]
        result = subprocess.run(command, cwd=stage, env=environment, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True, encoding="utf-8")
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        if module == TARGET:
            final_lines = [line for line in result.stdout.splitlines()
                           if line.startswith("'FranklForcingFiber.") and "depends on axioms:" in line]
            if final_lines != AXIOM_LINES:
                raise SystemExit("Fresh audit contains an unexpected declaration or axiom")
    print("Strict clean Lean build and both final axiom audits passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-dir", type=Path, help="new scratch directory for a serial build")
    parser.add_argument("--mathlib", type=Path, help="pinned Mathlib checkout used by lake env")
    args = parser.parse_args()
    if (args.build_dir is None) != (args.mathlib is None):
        parser.error("--build-dir and --mathlib must be given together")
    sources = verify_archive()
    if args.build_dir is not None:
        rebuild(sources, args.build_dir, args.mathlib)


if __name__ == "__main__":
    main()
