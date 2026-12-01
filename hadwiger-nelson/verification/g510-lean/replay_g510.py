#!/usr/bin/env python3
"""Kernel-check a pinned pure RUP trace in bounded, restartable modules.

Adapted unchanged in logic from
euler-36-officers-disconnected/verification/order17-lean-c15-c17/replay-case.py;
only the pins, the namespace (HN.G510) and the module tag (G510) differ.
"""

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import time
from pathlib import Path

from g510_memory import wait_memory


PINS = {
    510: ("402a62b9e2c4fabdecf8668d9df85f41c2011f2e3b17697cfa424d82ae8723e9",
          "183e86129ff6f2d90fb772b7afadd0d1341f95f1a482867129509b2af6cf20b1", 41633),
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
C17_PROFILES = {}
PINNED_LINUX_VERSION = "Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)"


def sha_file(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def prepare(data, target, case, core, trace, hint_budget, cache_size, expected_additions):
    shutil.copyfile(core, target / "core.cnf")
    shutil.copyfile(Path(__file__).with_name("FastRupDriver.lean"), target / "FastRupDriver.lean")
    core_lines = [row.split() for row in core.read_bytes().splitlines()
                  if row.strip() and not row.startswith(b"c")]
    header, *initial = core_lines
    if header[:2] != [b"p", b"cnf"] or len(initial) != int(header[3]):
        raise ValueError("invalid core header")
    if any(row[-1] != b"0" or b"0" in row[:-1] for row in initial):
        raise ValueError("expected one terminated clause per core line")
    live = {i: b" ".join(row[:-1]) for i, row in enumerate(initial, 1)}
    scope = "HN.G510"
    tag = "G510"
    core_module = tag + "ProofCore"
    units = [{"module": "FastRupDriver", "kind": "driver"},
             {"module": core_module, "kind": "core"}]

    def lean(module, source):
        (target / f"{module}.lean").write_text(source, encoding="utf-8", newline="\n")

    lean(core_module, f'import FastRupDriver\n\nnamespace {scope}\n\n'
         'rup_core core (include_str "core.cnf")\n\nend ' + scope + '\n')
    last_module = core_module
    for lo in range(1, len(initial) + 1, cache_size):
        hi = min(lo + cache_size - 1, len(initial))
        module = f"{tag}Inputs{lo:05}"
        lean(module, f'import {last_module}\n\n'
             f'rup_core_inputs {scope}.core {lo} {hi} (include_str "core.cnf")\n')
        units.append({"module": module, "kind": "input", "last_id": hi})
        last_module = module

    seeds, steps, in_band = {}, [], set()
    hints_used, additions, bands, last_id = 0, 0, 0, len(initial)
    reached_empty = False

    def finish(empty):
        nonlocal last_module, bands, hints_used
        bands += 1
        module = f"{tag}KernelTerminal" if empty else f"{tag}KernelBand{bands:03}"
        endpoint = "coreUnsat" if empty else f"through{last_id}"
        for suffix, rows in (("seeds", [f"{i} ".encode() + clause + b" 0 0\n"
                                        for i, clause in sorted(seeds.items())]),
                             ("steps", steps)):
            (target / f"{module}.{suffix}.lrat").write_bytes(b"".join(rows))
        lean(module, f'import {last_module}\n\nnamespace {scope}\n\n'
             f'rup_kernel_band {scope}.core {endpoint} (include_str "core.cnf")\n'
             f'  (include_str "{module}.seeds.lrat") (include_str "{module}.steps.lrat")\n\n'
             f'#print axioms {scope}.{endpoint}\n\nend {scope}\n')
        units.append({"module": module, "kind": "band", "last_id": last_id, "additions": additions,
                      "hints": hints_used, "audit": f"{scope}.{endpoint}"})
        last_module = module
        seeds.clear()
        steps.clear()
        in_band.clear()
        hints_used = 0

    with trace.open("rb") as stream:
        for raw in stream:
            fields = raw.split()
            if len(fields) < 3 or fields[-1] != b"0":
                raise ValueError("invalid LRAT row")
            raw_id = int(fields[0])
            if fields[1] == b"d":
                for field in fields[2:-1]:
                    live.pop(int(field), None)
                continue
            if reached_empty or raw_id <= last_id:
                raise ValueError(f"invalid addition order at {raw_id}")
            zero = fields.index(b"0", 1)
            clause = fields[1:zero]
            hints = [int(field) for field in fields[zero + 1:-1]]
            if not hints or any(hint <= 0 or hint not in live for hint in hints):
                raise ValueError(f"nonlive or nonpositive RUP hint at {raw_id}")
            if steps and hints_used + len(hints) > hint_budget:
                finish(False)
            for hint in hints:
                if hint not in in_band:
                    seeds[hint] = live[hint]
            steps.append(raw)
            hints_used += len(hints)
            additions += 1
            last_id = raw_id
            in_band.add(raw_id)
            live[raw_id] = b" ".join(clause)
            if not clause:
                reached_empty = True
                finish(True)
    if not reached_empty or additions != expected_additions:
        raise ValueError(f"unexpected trace endpoint or addition count {additions}")
    data["units"] = units
    data["sources"] = {p.name: sha_file(p) for p in sorted(target.iterdir()) if p.is_file()}
    return data


def audit(unit, transcript):
    if "audit" not in unit:
        return
    marker = f"'{unit['audit']}' depends on axioms: ["
    names = transcript.split(marker, 1)
    if len(names) != 2 or not set(names[1].split("]", 1)[0].replace("\n", "").replace(" ", "").split(",")) <= ALLOWED:
        raise ValueError(f"failed axiom audit for {unit['module']}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", type=int, choices=PINS)
    parser.add_argument("core", type=Path)
    parser.add_argument("trace", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--profile", choices=("original", *C17_PROFILES), default="original")
    parser.add_argument("--hints", type=int, default=45000)
    parser.add_argument("--cache-size", type=int, default=1024)
    parser.add_argument("--timeout", type=int, default=180)
    parser.add_argument("--max-bands", type=int)
    parser.add_argument("--core-only", action="store_true", help="build only the driver and exact CNF")
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--stage-only", action="store_true")
    parser.add_argument("--offline-linux-stage", action="store_true",
                        help="stage for the pinned x86-64 Linux Lean version without starting Lean")
    args = parser.parse_args()
    if min(args.hints, args.cache_size, args.timeout) < 1 or (
            args.max_bands is not None and args.max_bands < 0):
        parser.error("budgets must be positive, except that --max-bands can be zero")
    target = args.out.resolve()
    lean = args.lean.resolve()
    if args.offline_linux_stage:
        if not args.stage_only or args.resume:
            parser.error("--offline-linux-stage requires a fresh --stage-only run")
        version = PINNED_LINUX_VERSION
    else:
        wait_memory()
        version = subprocess.check_output([lean, "--version"], text=True, timeout=20).strip()
    if "version 4.36.0" not in version or "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" not in version:
        raise SystemExit("expected the archived Lean 4.36.0")
    core_pin, trace_pin, count = PINS[args.case]
    if args.profile != "original":
        if True:
            parser.error("alternate certificate profiles are available only for C17")
        trace_pin, count = C17_PROFILES[args.profile]
    hashes = sha_file(args.core), sha_file(args.trace)
    if hashes != (core_pin, trace_pin):
        raise SystemExit("unexpected numbered core or pure RUP trace hash")
    data = {"case": args.case, "core_sha256": hashes[0], "trace_sha256": hashes[1],
            "lean": version, "hints": args.hints, "cache_size": args.cache_size}
    if args.profile != "original":
        data["profile"] = args.profile
    manifest = target / "manifest.json"
    if args.resume:
        old = json.loads(manifest.read_bytes())
        if any(old.get(key) != value for key, value in data.items()):
            raise SystemExit("cannot resume a different case, toolchain or schedule")
        for name, expected in old["sources"].items():
            if sha_file(target / name) != expected:
                raise SystemExit(f"staged input changed: {name}")
        if sha_file(Path(__file__).with_name("FastRupDriver.lean")) != old["sources"]["FastRupDriver.lean"]:
            raise SystemExit("replay driver changed; start from a fresh directory")
        data = old
    else:
        target.mkdir()
        data = prepare(data, target, args.case, args.core, args.trace, args.hints, args.cache_size, count)
        manifest.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    print(f"G{args.case}: {len(data['units'])} build units", flush=True)
    if args.stage_only:
        return

    journal = target / "commands.jsonl"
    receipts = {}
    if args.resume and journal.exists():
        for line in journal.read_text(encoding="utf-8").splitlines():
            receipt = json.loads(line)
            receipts[receipt["module"]] = receipt
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(target), env.get("LEAN_PATH")]))
    bands = 0
    with journal.open("a", encoding="utf-8") as stream:
        for unit in data["units"]:
            if args.core_only and unit["kind"] not in ("driver", "core"):
                return
            if unit["kind"] == "band":
                if args.max_bands is not None and bands >= args.max_bands:
                    return
                bands += 1
            module = unit["module"]
            source = target / f"{module}.lean"
            obj = source.with_suffix(".olean")
            command = list(map(str, [lean, "-j1", "-M2450", "-DwarningAsError=true",
                                     "-R", target, "-o", obj, source]))
            past = receipts.get(module)
            if past and past["exit"] == 0 and past["command"] == command and obj.exists() and (
                    sha_file(obj) == past["olean_sha256"]):
                audit(unit, (target / past["log"]).read_text(encoding="utf-8"))
                print(f"{module} verified checkpoint", flush=True)
                continue
            receipts.clear()
            wait_memory()
            log = target / f"{module}-{time.time_ns()}.log"
            start = time.monotonic()
            with log.open("wb") as out:
                try:
                    status = subprocess.run(command, cwd=target, env=env, stdout=out, stderr=subprocess.STDOUT,
                                            timeout=args.timeout).returncode
                except subprocess.TimeoutExpired:
                    status = 124
            transcript = log.read_text(encoding="utf-8")
            if status == 0:
                audit(unit, transcript)
            elapsed = round(time.monotonic() - start, 2)
            receipt = {**unit, "command": command, "log": log.name, "exit": status,
                       "elapsed_seconds": elapsed, "olean_sha256": sha_file(obj) if status == 0 else None}
            print(json.dumps(receipt), file=stream, flush=True)
            print(f"{module}: exit {status} ({elapsed}s)", flush=True)
            print(transcript, end="", flush=True)
            if status:
                raise SystemExit(status)


if __name__ == "__main__":
    main()
