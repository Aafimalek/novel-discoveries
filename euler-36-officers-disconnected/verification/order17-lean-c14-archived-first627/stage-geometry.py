#!/usr/bin/env python3
"""Stage the C14 geometry link using the checked C13 construction as a template."""

import argparse
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile


ORIGINAL_SHA = "5744993e2a80ca64a9992b5585f08cbeb8102956fff18cb1bb4cffb1b0623168"
CORE_SHA = "1250abf3c7bab4709e3c5d22c4c57b0beb833052bf308092690668e7346ceb50"
C13_PACKET_SHA = "40d1d3df262d8ee455f11d16bd9fb2ae0d4d49a3c93407e174703029b1d7fb88"
CORE_MODULE = "EulerBatch.C14Archive"
CORE_THEOREM = "Euler.Batch.C14Archive.coreUnsat"


def require_sha(path, expected):
    actual = hashlib.sha256(path.read_bytes()).hexdigest()
    if actual != expected:
        raise SystemExit(f"{path}: expected {expected}, got {actual}")


def run(script, *args, cwd=None):
    subprocess.run([sys.executable, "-X", "utf8", str(script), *map(str, args)],
                   cwd=cwd, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path, help="hash-matched original C14 DIMACS")
    parser.add_argument("core", type=Path, help="hash-matched sorted C14 core DIMACS")
    parser.add_argument("output", type=Path, help="directory that does not yet exist")
    parser.add_argument("--core-module", default=CORE_MODULE)
    parser.add_argument("--core-theorem", default=CORE_THEOREM)
    args = parser.parse_args()
    out = args.output.resolve()
    c13 = Path(__file__).resolve().parents[1] / "order17-lean-c13-geometry-link" / "euler-c13-geometry-replay.tar.gz"
    require_sha(args.original, ORIGINAL_SHA)
    require_sha(args.core, CORE_SHA)
    require_sha(c13, C13_PACKET_SHA)
    out.mkdir()
    template = out / "template"
    canonical = out / "canonical"
    with tarfile.open(c13) as packet:
        packet.extractall(template, filter="data")
    run(template / "plan.py", "--original", args.original.resolve(), "--core",
        args.core.resolve(), "--codes", "111,1012,2201,3320", "--bridge", "C14",
        "--core-module", args.core_module, "--core-theorem", args.core_theorem,
        "--out", canonical)
    run(template / "verify-recipe-arithmetic.py", cwd=canonical)
    run(template / "gen-factored.py", cwd=canonical)
    shutil.copy2(template / "ArchiveCoreBlocks.lean", canonical)
    shutil.copy2(template / "replay-canonical.sh", canonical / "replay.sh")
    splitter = (template / "split_sources.py").read_text(encoding="utf-8")
    splitter = splitter.replace("C13", "C14").replace("EulerBatch.C14CoreSorted", args.core_module)
    split = canonical / "split_sources.py"
    split.write_text(splitter, encoding="utf-8")
    run(split, out / "split", cwd=canonical)
    print(f"plan.json sha256={hashlib.sha256((canonical / 'plan.json').read_bytes()).hexdigest()}")
    print("Lean sources staged; run the split replay with the pinned geometry dependencies.")


if __name__ == "__main__":
    main()
