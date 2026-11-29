#!/usr/bin/env python3
"""Build the archived C14 theorem from source in a fresh directory."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile
import time


PACKETS = [
    ("global-first48", "c14-global-first48-checked-source", "fa85e3a37ddd08a3697f956b58f11d7b712220357e7881d8b6544dfe39c4ad3e"),
    ("archived-first72", "c14-exact-global-first72-checked-source", "a520bd17616bbe12a25c69770903e6e3ce39e2a2ca137968afd32a839a2ddbdc"),
    ("archived-first288", "c14-exact-through9113-checked-source", "8bbae42ecfe92a78b4ff6db5d3b094f5b04a79feb203fc3f514491db64121dec"),
    ("archived-first360", "c14-exact-through9185-checked-source", "6e6af684411d03ea8ac0141aa1125bb662ebdcec5c3f1f79410117c5c9749c36"),
    ("archived-first416", "c14-exact-through9241-checked-source", "ed1ada2498bf246afaf2406e23f13c9ab94d5901a7168b3c82e4e28bf95e2498"),
    ("archived-first453", "c14-exact-through9278-checked-source", "0f1a9f8e2d92fc14bf02a1ab8fb852dccffcb7602938ca2d33313aea19833ac3"),
    ("archived-first548", "c14-exact-through9373-checked-source", "0608ab4996f498b97536ecf2a25e5ab3a1b754b267958d3c45c03e2fa0eedff8"),
    ("archived-first585", "c14-exact-through9410-checked-source", "ffd9b170081e6db8c17b98b09062e279a56663f225ecfba920add0c7a820a4d8"),
    ("archived-first598", "c14-exact-through9423-checked-source", "9f9bb07c09de67f3ef6a0f38ae4e2cb3d12e1b20b15fd842ad22518e06e078d6"),
    ("archived-first599", "c14-row11641-exact-through9424-checked-source", "855e0c1c3234bae904b20c36059ee060aa14b36cdbe0274f79f0c5ae05e9d4f5"),
    ("archived-first604", "c14-exact-through9429-checked-source", "f750dab12c715cb574287d3e9779db4835cb98d78d254399a8f40b348f4cd7e7"),
    ("archived-first614", "c14-through9439-source", "d772aaa06b86f2ee86b4f940b3ef500a7556c51b8ece104a3ee582e1fb74db56"),
    ("archived-first615", "c14-through9440-source", "981b28b43cfd2ded757cf2f35e61918e20e3aa3adaa38e1c27b7aab8f5285572"),
    ("archived-first627", "c14-through9452-replay", "285e627fe8880e4bef265189b767bb1cd2ca91e59c6712cf75b80cbbd46655f4"),
]
CORE_SHA = "1250abf3c7bab4709e3c5d22c4c57b0beb833052bf308092690668e7346ceb50"
THEOREM = "Euler.C14.Production.exactArchiveThrough9452"
AUDIT_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="directory that does not yet exist")
    parser.add_argument("--lean", required=True, type=Path, help="pinned Lean executable")
    parser.add_argument("--manifest", required=True, type=Path, help="LatinGap lake-manifest.json")
    parser.add_argument("--packages", required=True, type=Path, help="built pinned Mathlib packages directory")
    parser.add_argument("--timeout", type=int, default=90, help="seconds per Lean process")
    parser.add_argument("--batch-size", type=int, default=1,
                        help="sources per Lean process; 1 compiles the original files")
    parser.add_argument("--stop-after", type=int, help="stop after this many build units")
    parser.add_argument("--resume", action="store_true",
                        help="reuse successful build units whose source and object digests still match")
    args = parser.parse_args()
    if args.batch_size < 1 or args.timeout < 1 or (args.stop_after is not None and args.stop_after < 1):
        parser.error("batch size, timeout and stop count must be positive")
    out = args.output.resolve()
    lean = args.lean.resolve()
    packages = args.packages.resolve()
    verification = Path(__file__).resolve().parents[1]
    manifest = json.loads(args.manifest.read_bytes())
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if not version.startswith("Lean (version 4.36.0,") or "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" not in version:
        raise SystemExit(f"Expected the archived Lean release, got {version}")
    if args.resume:
        previous_inputs = json.loads((out / "inputs.json").read_bytes())
        journal_path = out / "commands.jsonl"
        receipts = {
            Path(record["command"][-1]).stem: record
            for line in journal_path.read_text(encoding="utf-8").splitlines()
            if (record := json.loads(line))["status"] == 0
        }
    else:
        out.mkdir()
        previous_inputs, receipts = None, {}
        journal_path = out / "commands.jsonl"
    olean = out / "olean"
    olean.mkdir(exist_ok=args.resume)
    logs = out / "logs"
    logs.mkdir(exist_ok=args.resume)
    env = os.environ.copy()
    dep_paths, revisions = [str(olean)], {}
    for package in manifest["packages"]:
        name = package["name"]
        repo = packages / name
        revision = subprocess.check_output(["git", "-C", repo, "rev-parse", "HEAD"], text=True).strip()
        dirty = subprocess.check_output(
            ["git", "-C", repo, "status", "--porcelain", "--untracked-files=no"], text=True
        ).strip()
        if dirty or revision != package["rev"]:
            raise SystemExit(f"{name} must be a clean checkout at {package['rev']}")
        revisions[name] = revision
        build = repo / ".lake" / "build" / "lib" / "lean"
        if build.is_dir():
            dep_paths.append(str(build))
    if revisions.get("mathlib") != "fc4f59e577feb1a4956671bc04ac18aaaf8cd842":
        raise SystemExit("expected the archived Mathlib revision")
    env["LEAN_PATH"] = os.pathsep.join(dep_paths)
    modules = {}
    archive_hashes = {}
    for i, (folder, stem, expected) in enumerate(PACKETS):
        archive = verification / f"order17-lean-c14-{folder}" / f"{stem}.tar.gz"
        actual = sha256(archive)
        if actual != expected:
            raise SystemExit(f"{archive.name}: expected {expected}, got {actual}")
        archive_hashes[archive.name] = actual
        packet = out / f"p{i:02d}"
        if not args.resume:
            with tarfile.open(archive) as source:
                source.extractall(packet, filter="data")
        for path in sorted(packet.rglob("*.lean")):
            previous = modules.setdefault(path.stem, path)
            if path.read_bytes() != previous.read_bytes():
                raise SystemExit(f"conflicting copies of {path.stem}")
    core = out / "p01" / "c14-sorted-core.cnf"
    if sha256(core) != CORE_SHA:
        raise SystemExit("incorrect embedded sorted C14 core")

    order = []
    seen = set()

    def visit(module):
        if module in seen:
            return
        seen.add(module)
        if module.startswith(("Lean.", "Mathlib.")):
            return
        src = modules[module]
        for dependency in re.findall(r"^import (\S+)", src.read_text(encoding="utf-8"), re.M):
            visit(dependency)
        order.append(src)

    visit("C14ExactThrough9452")
    units = order
    if args.batch_size > 1:
        grouped = out / "grouped"
        grouped.mkdir(exist_ok=args.resume)
        units = []
        for start in range(0, len(order), args.batch_size):
            sources = order[start:start + args.batch_size]
            imports = set()
            body = []
            for src in sources:
                text = src.read_text(encoding="utf-8")
                if re.search(r"^module\b", text, re.M):
                    raise SystemExit(f"cannot group a Lean module declaration from {src.name}")
                for name in re.findall(r"^import (\S+)", text, re.M):
                    if name not in modules:
                        imports.add(name)
                text = re.sub(r"^import \S+\n", "", text, flags=re.M)
                core_path = Path(os.path.relpath(core, grouped)).as_posix()
                text = text.replace('include_str "c14-sorted-core.cnf"', f'include_str "{core_path}"')
                body.append(f"\nsection\n-- {src.name}\n{text}\nend\n")
            if units:
                imports.add(units[-1].stem)
            batch = grouped / f"C14Replay{len(units):03d}.lean"
            data = ("".join(f"import {name}\n" for name in sorted(imports)) + "".join(body)).encode()
            if args.resume:
                if batch.read_bytes() != data:
                    raise SystemExit(f"grouped source changed: {batch}")
            else:
                batch.write_bytes(data)
            units.append(batch)
    inputs = {
        "lean": version,
        "manifest_sha256": sha256(args.manifest),
        "packages": revisions,
        "archives": archive_hashes,
        "core_sha256": CORE_SHA,
        "sources": {str(src.relative_to(out)): sha256(src) for src in order},
        "build_units": {str(src.relative_to(out)): sha256(src) for src in units},
    }
    if args.resume:
        if previous_inputs != inputs:
            raise SystemExit("inputs changed; use a fresh output directory")
    else:
        (out / "inputs.json").write_text(json.dumps(inputs, indent=2) + "\n", encoding="utf-8")
    with journal_path.open("a" if args.resume else "w", encoding="utf-8") as journal:
        for i, src in enumerate(units, 1):
            name = src.stem
            object_path = olean / f"{name}.olean"
            command = [
                str(lean), "-j1", "-M2450", "-DwarningAsError=true",
                "-R", str(src.parent), "-o", str(object_path), str(src),
            ]
            log = logs / f"{name}.log"
            receipt = receipts.get(name)
            if receipt and receipt["command"] == command and object_path.is_file() and (
                    sha256(object_path) == receipt.get("olean_sha256")):
                log = logs / receipt.get("log", log.name)
                print(f"{i}/{len(units)} {name} (verified checkpoint)", flush=True)
                if i == args.stop_after and i < len(units):
                    print(f"Stopped at {i}/{len(units)} verified build units; endpoint pending.")
                    return
                continue
            # All later units can import this unit.
            receipts.clear()
            if log.exists():
                log = logs / f"{name}-{time.time_ns()}.log"
            print(f"{i}/{len(units)} {name}", flush=True)
            started = time.monotonic()
            with log.open("wb") as stream:
                try:
                    result = subprocess.run(command, cwd=src.parent, env=env,
                                            stdout=stream, stderr=subprocess.STDOUT,
                                            timeout=args.timeout)
                    status = result.returncode
                except subprocess.TimeoutExpired:
                    status = "timeout"
            print(json.dumps({
                "command": command, "cwd": str(src.parent), "status": status,
                "seconds": round(time.monotonic() - started, 3),
                "olean_sha256": sha256(object_path) if status == 0 else None,
                "log": log.name,
            }), file=journal, flush=True)
            if status != 0:
                print(log.read_text(encoding="utf-8", errors="replace"), end="")
                raise SystemExit(f"{name}: {status}; see {log}")
            if i == args.stop_after and i < len(units):
                print(f"Stopped at {i}/{len(units)} verified build units; endpoint pending.")
                return
    audit = log.read_text(encoding="utf-8")
    found = re.search(rf"'{re.escape(THEOREM)}' depends on axioms: \[([^\]]+)\]", audit)
    if not found or {name.strip() for name in found[1].split(",")} != AUDIT_AXIOMS:
        raise SystemExit(f"unexpected final axiom audit:\n{audit}")
    print(audit, end="")


if __name__ == "__main__":
    main()
