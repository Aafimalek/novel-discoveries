#!/usr/bin/env python3
"""Attempt bounded kernel replay of the archived C14 tail in fresh processes."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prefix", type=Path, help="output of replay-archived628.py")
    parser.add_argument("tail", type=Path, help="new output directory")
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--additions", type=int, default=128)
    parser.add_argument("--timeout", type=int, default=160)
    parser.add_argument("--max-bands", type=int, help="compile at most this many tail bands")
    parser.add_argument("--resume", action="store_true", help="reuse verified successful tail objects")
    args = parser.parse_args()
    if args.additions < 1 or args.timeout < 1 or (args.max_bands is not None and args.max_bands < 1):
        parser.error("band size, timeout, and band limit must be positive")
    prefix = args.prefix.resolve()
    tail = args.tail.resolve()
    tail.mkdir(exist_ok=args.resume)
    journal_path = tail / "commands.jsonl"
    receipts = {}
    if args.resume:
        for line in journal_path.read_text(encoding="utf-8").splitlines():
            record = json.loads(line)
            if record["exit"] == 0:
                receipts[Path(record["command"][-1]).stem] = record
    core = (prefix / "1.cnf").read_bytes()
    trace = (prefix / "1.lrat").read_bytes()
    if hashlib.sha256(core).hexdigest() != "1250abf3c7bab4709e3c5d22c4c57b0beb833052bf308092690668e7346ceb50":
        raise SystemExit("wrong C14 core")
    if hashlib.sha256(trace).hexdigest() != "bc70268e380895a051d8a6c2b354a3af0dd39318d2e4595b321563d85257b101":
        raise SystemExit("wrong C14 trace")
    if args.resume and ((tail / "1.cnf").read_bytes() != core or (tail / "1.lrat").read_bytes() != trace):
        raise SystemExit("tail input files changed")
    if not args.resume:
        (tail / "1.cnf").write_bytes(core)
        (tail / "1.lrat").write_bytes(trace)
    shutil.copyfile(Path(__file__).with_name("RupContinueDriver.lean"), tail / "RupContinueDriver.lean")
    additions = []
    for raw in trace.splitlines():
        fields = raw.split()
        if fields[1] != b"d":
            additions.append(int(fields[0]))
    if len(additions) != 5085 or (additions[627], additions[-1]) != (11673, 17658):
        raise SystemExit("unexpected archived row order")

    modules = ["RupContinueDriver"]
    previous = "C14DirectPrefix"
    terminal = False
    for i, start in enumerate(range(628, len(additions), args.additions), 1):
        if args.max_bands is not None and i > args.max_bands:
            break
        stop = min(len(additions), start + args.additions)
        lo, hi = additions[start - 1], additions[stop - 1]
        name = f"C14RawBand{i:02d}"
        terminal = stop == len(additions)
        theorem = "coreUnsat" if terminal else f"through{hi}"
        source = f"""import RupContinueDriver
import {previous}

namespace Euler.Batch.C14Archive

rup_continue {theorem} Euler.C14.Production.ordered11673 11673 {lo} {hi} (include_str "1.cnf") (include_str "1.lrat")

#print axioms Euler.Batch.C14Archive.{theorem}

end Euler.Batch.C14Archive
"""
        (tail / f"{name}.lean").write_text(source, encoding="utf-8", newline="\n")
        modules.append(name)
        previous = name
    print(f"{len(modules) - 1} tail bands staged", flush=True)
    env = os.environ.copy()
    inherited = env.get("LEAN_PATH", "")
    env["LEAN_PATH"] = os.pathsep.join(path for path in [str(tail), str(prefix), inherited] if path)
    with journal_path.open("a" if args.resume else "w", encoding="utf-8") as journal:
        for name in modules:
            source = tail / f"{name}.lean"
            obj = source.with_suffix(".olean")
            args_list = list(map(str, [args.lean.resolve(), "-j1", "-M2450", "-DwarningAsError=true",
                                      "-R", tail, "-o", obj, source]))
            source_sha = hashlib.sha256(source.read_bytes()).hexdigest()
            past = receipts.get(name)
            log = source.with_suffix(".log")
            if past and past["command"] == args_list and source_sha == past["source_sha256"] and (
                    obj.is_file() and hashlib.sha256(obj.read_bytes()).hexdigest() == past["olean_sha256"]):
                log = tail / past.get("log", log.name)
                print(f"{name} (verified checkpoint)", flush=True)
                continue
            receipts.clear()
            print(name, flush=True)
            if log.exists():
                log = tail / f"{name}-retry-{sum(1 for f in tail.glob(name + '*.log'))}.log"
            with log.open("wb") as stream:
                try:
                    code = subprocess.run(args_list, cwd=tail, env=env, stdout=stream,
                                          stderr=subprocess.STDOUT, timeout=args.timeout).returncode
                except subprocess.TimeoutExpired:
                    code = 124
            record = {"command": args_list, "exit": code, "timeout_seconds": args.timeout, "log": log.name,
                      "source_sha256": source_sha,
                      "olean_sha256": hashlib.sha256(obj.read_bytes()).hexdigest() if code == 0 else None}
            print(json.dumps(record), file=journal, flush=True)
            print(log.read_text(encoding="utf-8"), end="")
            if code:
                raise SystemExit(f"{name}: exit {code}; see {log}")
    if terminal:
        audit = log.read_text(encoding="utf-8")
        if "'Euler.Batch.C14Archive.coreUnsat' depends on axioms: [propext]" not in audit:
            raise SystemExit("unexpected terminal axiom audit")


if __name__ == "__main__":
    main()
