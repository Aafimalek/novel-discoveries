"""Verify the archived Lean input, optionally rebuilding the local closure."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import time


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


def stage_unused_binder_fix(sources):
    module = "FranklFewIsolates"
    source = sources[module]
    start = source.index(b"theorem unique_source_all_nonisolates_present")
    end = source.index(b"\n/--", start)
    declaration = source[start:end]
    if re.findall(rb"\bhp\b", declaration) != [b"hp"] or b"(hp : " not in declaration:
        raise SystemExit("Expected hp only in the archived binder declaration")
    fixed = declaration.replace(b"(hp : ", b"(_hp : ", 1)
    patched = source[:start] + fixed + source[end:]
    print(f"Staging {module}.lean with unused binder hp renamed to _hp.")
    print(f"Staged module SHA-256: {hashlib.sha256(patched).hexdigest()}")
    return {**sources, module: patched}


def wait_for_windows_memory(minimum_kb):
    if minimum_kb is None:
        return
    command = ["powershell.exe", "-NoProfile", "-NonInteractive", "-Command",
               "(Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory"]
    while True:
        free_kb = int(subprocess.check_output(command, text=True).strip())
        if free_kb >= minimum_kb:
            return
        print(f"Waiting 60 s for memory: {free_kb:,} KB free, require {minimum_kb:,} KB.",
              flush=True)
        time.sleep(60)


def rebuild(sources, build_dir, mathlib, windows_free_kb):
    wait_for_windows_memory(windows_free_kb)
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
        wait_for_windows_memory(windows_free_kb)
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
    parser.add_argument("--stage-unused-binder-fix", action="store_true",
                        help="rename the unused hp binder in the staged FewIsolates module")
    parser.add_argument("--windows-free-kb", type=int,
                        help="wait for this much free Windows memory before each Lean process")
    args = parser.parse_args()
    if (args.build_dir is None) != (args.mathlib is None):
        parser.error("--build-dir and --mathlib must be given together")
    if args.windows_free_kb is not None and (
            os.name != "nt" or args.build_dir is None or args.windows_free_kb <= 0):
        parser.error("--windows-free-kb requires a Windows rebuild and a positive threshold")
    sources = verify_archive()
    if args.stage_unused_binder_fix:
        sources = stage_unused_binder_fix(sources)
    if args.build_dir is not None:
        rebuild(sources, args.build_dir, args.mathlib, args.windows_free_kb)


if __name__ == "__main__":
    main()
