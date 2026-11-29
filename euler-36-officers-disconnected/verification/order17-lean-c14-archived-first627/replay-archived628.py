#!/usr/bin/env python3
"""Rebuild both exact indexed archive endpoints, through dense slot 9452 inclusive."""

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile


AUDIT = "[propext, Classical.choice, Quot.sound]"
CORE_SHA = "1250abf3c7bab4709e3c5d22c4c57b0beb833052bf308092690668e7346ceb50"
TRACE_SHA = "bc70268e380895a051d8a6c2b354a3af0dd39318d2e4595b321563d85257b101"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="scratch directory that does not yet exist")
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--packages", type=Path, required=True)
    parser.add_argument("--reuse-base", type=Path, help="optional existing grouped archive checkpoint")
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    output = args.output.resolve()
    output.mkdir()
    base = args.reuse_base.resolve() if args.reuse_base else output / "base"
    replay = [sys.executable, str(here / "replay-prefix.py"), str(base), "--batch-size", "10",
              "--stop-after", "9", "--timeout", "300", "--lean", str(args.lean),
              "--manifest", str(args.manifest), "--packages", str(args.packages)]
    if args.reuse_base:
        replay.append("--resume")
    with (output / "base.log").open("wb") as log:
        subprocess.run(replay, stdout=log, stderr=subprocess.STDOUT, check=True)
    first24 = here.parent / "order17-lean-c14-archived-first24" / "c14-first24-exact-archive-checked-source.tar.gz"
    with tarfile.open(first24) as packet:
        core = packet.extractfile("c14-sorted-core.cnf").read()
    trace = gzip.decompress((here / "c14-sorted-original.lrat.gz").read_bytes())
    if hashlib.sha256(core).hexdigest() != CORE_SHA or hashlib.sha256(trace).hexdigest() != TRACE_SHA:
        raise SystemExit("unexpected exact C14 input hash")
    (output / "1.cnf").write_bytes(core)
    (output / "1.lrat").write_bytes(trace)
    manifest = json.loads(args.manifest.read_bytes())
    library = [output, base / "olean"]
    for entry in manifest["packages"]:
        path = args.packages.resolve() / entry["name"] / ".lake" / "build" / "lib" / "lean"
        if path.is_dir():
            library.append(path)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, library))
    lean = args.lean.resolve()
    modules = ("RupThroughDriver", "C14DirectPrefix", "C14DirectCoreIdentity", "C14DirectBind")
    with (output / "commands.jsonl").open("w", encoding="utf-8") as journal:
        for name in modules:
            source = output / f"{name}.lean"
            obj = source.with_suffix(".olean")
            shutil.copyfile(here / source.name, source)
            command = list(map(str, [lean, "-j1", "-M2450", "-DwarningAsError=true",
                                     "-R", output, "-o", obj, source]))
            log_path = source.with_suffix(".log")
            with log_path.open("wb") as log:
                subprocess.run(command, cwd=output, env=env, stdout=log, stderr=subprocess.STDOUT,
                               timeout=180, check=True)
            print(json.dumps({
                "command": command,
                "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
                "olean_sha256": hashlib.sha256(obj.read_bytes()).hexdigest(),
            }), file=journal, flush=True)
    audit = log_path.read_text(encoding="utf-8")
    for suffix in (9452, 9453):
        if f"'Euler.C14.Production.exactArchiveThrough{suffix}' depends on axioms: {AUDIT}" not in audit:
            raise SystemExit(f"failed final audit for {suffix}:\n{audit}")
    print(audit, end="")


if __name__ == "__main__":
    main()
