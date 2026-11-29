#!/usr/bin/env python3
"""Stage and optionally check bounded C15–C17 Lean RUP bands."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

from importlib.util import module_from_spec, spec_from_file_location

HERE = Path(__file__).resolve().parent
spec = spec_from_file_location("prefix", HERE / "stage-other-prefixes.py")
prefix = module_from_spec(spec)
spec.loader.exec_module(prefix)

# Total additions, raw IDs after additions 128 and 256.
COUNTS = {15: (7116, 12495, 12744), 16: (8374, 11910, 12433), 17: (40172, 13550, 14135)}


def scan(trace, expected, nvars):
    digest = hashlib.sha256()
    endings = []
    offset = 0
    empty_at = None
    last = -1
    with trace.open("rb") as stream:
        for raw in stream:
            digest.update(raw)
            offset += len(raw)
            fields = raw.split()
            if len(fields) < 3 or fields[-1] != b"0":
                raise ValueError("malformed LRAT row")
            row = int(fields[0])
            if fields[1] == b"d":
                continue
            if empty_at is not None:
                raise ValueError("learned clause after terminal empty clause")
            if row <= last:
                raise ValueError("non-increasing learned IDs")
            split = fields.index(b"0", 1)
            literals = [int(x) for x in fields[1:split]]
            if any(abs(x) > nvars for x in literals) or any(int(x) <= 0 for x in fields[split + 1:-1]):
                raise ValueError("out-of-bounds literal or non-RUP hint")
            endings.append((row, offset, digest.hexdigest() if (len(endings) + 1) % 128 == 0 or not literals else None))
            if not literals:
                empty_at = row
            last = row
    if digest.hexdigest() != expected or empty_at is None:
        raise ValueError("wrong LRAT bytes or missing terminal empty clause")
    return endings


def source(case, theorem, first, low, high, previous=None):
    ns = f"Euler.Batch.C{case}"
    if previous is None:
        imports = "import RupThroughDriver"
        cmd = f"rup_through {theorem} {high}"
    else:
        imports = f"import RupContinueDriver\nimport {previous}"
        cmd = f"rup_continue {theorem} {ns}.first128 {first} {low} {high}"
    # All bands deliberately use the original first128 proof namespace:
    # rup_continue registers new declarations under that same prefix.
    return (f"{imports}\n\nnamespace {ns}\n\n"
            f'{cmd} (include_str "core.cnf") (include_str "prefix.lrat")\n\n'
            f"#print axioms {ns}.{theorem}\n\nend {ns}\n")


def plan(case, endings, limit):
    count, first, second = COUNTS[case]
    if len(endings) != count or (endings[127][0], endings[255][0]) != (first, second):
        raise ValueError("wrong additions count or archived checkpoint IDs")
    records = []
    previous = None
    for k, start in enumerate(range(0, count, 128)):
        if k == limit:
            break
        end = min(start + 128, count)
        high, offset, pin = endings[end - 1]
        if end == count:
            name, theorem = f"C{case}KernelTerminal", "coreUnsat"
        elif k == 0:
            name, theorem = f"C{case}First128", "first128"
        else:
            name, theorem = f"C{case}RupBand{k:03d}", f"through{end}"
        low = endings[start - 1][0] if start else None
        records.append((name, theorem, offset, pin, source(case, theorem, first, low, high, previous)))
        previous = name
    return records


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("case", type=int, choices=COUNTS)
    ap.add_argument("core", type=Path)
    ap.add_argument("trace", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--lean", type=Path, help="without this, stage sources only")
    ap.add_argument("--bands", type=int, help="cap total bands, including the first 128")
    ap.add_argument("--timeout", type=int, default=180, help="per Lean process, seconds")
    args = ap.parse_args()
    if (args.bands is not None and args.bands < 1) or args.timeout < 1:
        ap.error("positive bounds required")
    case, core, trace = args.case, args.core.read_bytes(), args.trace.resolve()
    csha, tsha = prefix.PINS[case]
    if hashlib.sha256(core).hexdigest() != csha:
        ap.error(f"wrong C{case} core bytes")
    header = next(line.split() for line in core.splitlines() if line.startswith(b"p cnf "))
    try:
        records = plan(case, scan(trace, tsha, int(header[2])), args.bands)
    except ValueError as exc:
        ap.error(str(exc))
    out = args.output.resolve()
    out.mkdir()
    (out / "core.cnf").write_bytes(core)
    drivers = ["RupThroughDriver", "RupContinueDriver"]
    for name in drivers:
        shutil.copyfile(HERE / f"{name}.lean", out / f"{name}.lean")
    for name, _, _, _, code in records:
        (out / f"{name}.lean").write_text(code, encoding="utf-8", newline="\n")
    with (out / "bands.jsonl").open("w", encoding="utf-8") as journal:
        for name, theorem, offset, pin, _ in records:
            print(json.dumps({"module": name, "theorem": f"Euler.Batch.C{case}.{theorem}",
                              "trace_prefix_bytes": offset, "trace_prefix_sha256": pin}), file=journal)
    print(f"staged {len(records)} bands for C{case}", flush=True)
    if args.lean is None:
        return
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(x for x in (str(out), env.get("LEAN_PATH")) if x)
    exe = args.lean.resolve()
    jobs = [(driver, None, 0, None) for driver in drivers] + [(n, t, o, p) for n, t, o, p, _ in records]
    digest = hashlib.sha256()
    done = 0
    with trace.open("rb") as inp, (out / "prefix.lrat").open("wb") as pfx, (
            out / "checks.jsonl").open("w", encoding="utf-8") as journal:
        for name, theorem, offset, pin in jobs:
            while done < offset:
                chunk = inp.read(min(1 << 20, offset - done))
                if not chunk:
                    raise EOFError("trace changed during replay")
                pfx.write(chunk)
                digest.update(chunk)
                done += len(chunk)
            pfx.flush()
            if pin is not None and digest.hexdigest() != pin:
                raise ValueError("trace changed during replay")
            src = out / f"{name}.lean"
            obj = src.with_suffix(".olean")
            cmd = [str(exe), "-j1", "-M2450", "-DwarningAsError=true",
                   "-R", str(out), "-o", str(obj), str(src)]
            log = src.with_suffix(".log")
            with log.open("wb") as stream:
                try:
                    status = subprocess.run(cmd, cwd=out, env=env, stdout=stream,
                                            stderr=subprocess.STDOUT, timeout=args.timeout).returncode
                except subprocess.TimeoutExpired:
                    status = 124
            audit = f"'Euler.Batch.C{case}.{theorem}' depends on axioms: [propext]"
            good = status == 0 and obj.is_file() and (not theorem or audit in log.read_text().splitlines())
            print(json.dumps({"module": name, "command": cmd, "exit": status,
                              "accepted": good, "trace_prefix_sha256": digest.hexdigest(),
                              "source_sha256": hashlib.sha256(src.read_bytes()).hexdigest(),
                              "olean_sha256": hashlib.sha256(obj.read_bytes()).hexdigest() if good else None}),
                  file=journal, flush=True)
            if not good:
                raise SystemExit(f"{name}: Lean or axiom audit failed; see {log}")
            print(f"{name}: checked", flush=True)


if __name__ == "__main__":
    main()
