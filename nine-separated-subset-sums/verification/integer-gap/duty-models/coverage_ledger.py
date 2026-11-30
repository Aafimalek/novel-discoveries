#!/usr/bin/env python3
"""Audit pinned certificates and test interval coverage of the 293 duty models."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
import json
from math import isfinite
from pathlib import Path
import re
import subprocess
import sys
from tempfile import NamedTemporaryFile


HERE = Path(__file__).resolve().parent
CHECKER = HERE / "check_sep_bb.py"
FOLD_RULE = HERE / "close_fold.py"
MODELS_SHA = "c41a06b604aa0840b0f9652061e2980a662d987304c572a2a8b8178bb75fa47c"
DOMAINS = {
    "close": (Fraction(1), Fraction(1)),
    "low45": (Fraction(4), Fraction(9, 2)),
    "high6": (Fraction(6), Fraction(61)),
}


def read_models(path):
    data = path.read_bytes()
    if sha256(data).hexdigest() != MODELS_SHA:
        raise ValueError("incorrect model bytes")
    models = json.loads(data)["duties"]
    by_id = {model["id"]: model for model in models}
    phases = defaultdict(set)
    for model in models:
        branch, word = model["branch"], model["word"]
        phases[word].add(branch)
        rows = {(tuple(a), b) for a, b in model["rows"]}
        if branch == "close":
            evidence = {((0,) * 6 + (1, -1, 0), -1), ((0,) * 6 + (-1, 1, 0), 1)}
        elif branch == "low45":
            evidence = {((0,) * 6 + (1, -1, 0), -4), ((0,) * 6 + (-2, 2, 0), 9)}
        else:
            # The last three rows below sum to e <= 61, with e = x8 - x7.
            evidence = {
                ((0,) * 6 + (1, -1, 0), -6),
                ((0,) * 6 + (-1, 0, 0), -88),
                ((0,) * 6 + (0, 1, -1), -1),
                ((0,) * 6 + (0, 0, 1), 150),
            }
        if not evidence <= rows:
            raise ValueError(f"missing domain evidence in {model['id']}")
    census = Counter(model["branch"] for model in models)
    if (len(models) != len(by_id) or census != {"close": 49, "high6": 122, "low45": 122}
            or len(phases) != 122 or any(not {"high6", "low45"} <= p for p in phases.values())):
        raise ValueError("unexpected census")
    return by_id


def certificate_paths(manifests):
    paths = {}
    for manifest in manifests:
        for line in manifest.read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            digest, filename = line.split(maxsplit=1)
            filename = filename.removeprefix("*")
            if not re.fullmatch(r"[0-9a-f]{64}", digest):
                raise ValueError(f"bad checksum in {manifest}")
            if not re.fullmatch(r"[A-Za-z0-9._-]+\.json\.gz", filename):
                raise ValueError(f"bad certificate filename in {manifest}")
            cert = manifest.parent.resolve() / filename
            if cert in paths and paths[cert] != digest:
                raise ValueError(f"conflicting checksums for {cert}")
            paths[cert] = digest
    return paths


def audit(models_path, models, cert, digest, seconds):
    base = {"filename": cert.name, "tree_sha256": digest}
    try:
        command = [sys.executable, "-I", str(CHECKER), str(models_path), str(cert), digest]
        replay = subprocess.run(command, text=True, capture_output=True, check=False, timeout=seconds)
    except subprocess.TimeoutExpired:
        return {**base, "status": "timeout"}
    if replay.returncode != 0:
        return {**base, "status": "rejected", "diagnostic": replay.stderr.strip()[-400:]}
    receipt = json.loads(replay.stdout)
    if (receipt.get("verified") is not True or receipt.get("tree_sha256") != digest
            or models[receipt["duty"]]["word"] != receipt["word"]):
        raise ValueError(f"invalid successful receipt for {cert}")
    return {**base, **receipt, "status": "verified"}


def union_on_domain(domain, intervals):
    lower, upper = domain
    merged = []
    clipped = sorted((max(lower, lo), min(upper, upper if hi is None else hi))
                     for lo, hi in intervals)
    for lo, hi in clipped:
        if lo > hi:
            continue
        if merged and lo <= merged[-1][1]:
            merged[-1] = (merged[-1][0], max(merged[-1][1], hi))
        else:
            merged.append((lo, hi))
    return merged


def make_ledger(models, receipts):
    intervals = defaultdict(list)
    for receipt in receipts:
        if receipt["status"] != "verified":
            continue
        duty = receipt["duty"]
        domain = DOMAINS[models[duty]["branch"]]
        sl = receipt["slice"]
        intervals[duty].append(domain if sl is None else
                               (Fraction(sl[0]), None if sl[1] is None else Fraction(sl[1])))
    branches = []
    orientations = defaultdict(list)
    for duty, model in models.items():
        domain = DOMAINS[model["branch"]]
        merged = union_on_domain(domain, intervals[duty])
        closed = merged == [domain]
        orientations[model["word"]].append(closed)
        branches.append({
            "id": duty, "word": model["word"], "domain": list(map(str, domain)),
            "checked_cover": [list(map(str, pair)) for pair in merged], "closed": closed,
        })
    closed_orientations = sum(all(flags) for flags in orientations.values())
    wide = defaultdict(list)
    for branch in branches:
        if branch["id"].startswith("W"):
            wide[branch["word"]].append(branch["closed"])
    closed_wide = sum(all(flags) for flags in wide.values())
    closed_close = sum(record["closed"] for record in branches if record["id"].startswith("C"))
    summary = {
        "branch_models": len(branches), "closed_branch_models": sum(b["closed"] for b in branches),
        "original_duties": 171, "closed_duties": closed_wide + closed_close,
        "orientations": len(orientations), "closed_orientations": closed_orientations,
    }
    pins = {f"{name}_sha256": sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
            for name, path in (("checker", CHECKER), ("fold_rule", FOLD_RULE))}
    return {"models_sha256": MODELS_SHA, **pins, "summary": summary,
            "certificates": receipts, "branches": branches}


def write_ledger(path, ledger, *, replace=False):
    content = json.dumps(ledger, indent=2, sort_keys=True) + "\n"
    if not replace:
        with path.open("x", encoding="utf-8", newline="\n") as out:
            out.write(content)
        return
    with NamedTemporaryFile("w", encoding="utf-8", newline="\n", dir=path.parent, delete=False) as out:
        scratch = Path(out.name)
        out.write(content)
    scratch.replace(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("models", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--manifest", action="append", type=Path, default=[])
    parser.add_argument("--limit", type=int, default=1, help="maximum certificates checked in this run")
    parser.add_argument("--timeout", type=float, default=10, help="wall limit per certificate in seconds")
    parser.add_argument("--checkpoint", action="store_true",
                        help="atomically save coverage and print a receipt after each attempt")
    parser.add_argument("--require-complete", action="store_true")
    args = parser.parse_args()
    if args.limit < 0 or not isfinite(args.timeout) or args.timeout <= 0:
        parser.error("use a nonnegative certificate limit and positive finite timeout")
    if args.out.exists():
        parser.error("output path already exists")
    models = read_models(args.models)
    paths = sorted(certificate_paths(args.manifest).items())
    receipts = [{"filename": cert.name, "tree_sha256": digest, "status": "unreplayed"}
                for cert, digest in paths]
    ledger = make_ledger(models, receipts)
    if args.checkpoint:
        write_ledger(args.out, ledger)
    for index, (cert, digest) in enumerate(paths[:args.limit]):
        receipt = audit(args.models, models, cert, digest, args.timeout)
        receipts[index] = receipt
        if args.checkpoint:
            ledger = make_ledger(models, receipts)
            write_ledger(args.out, ledger, replace=True)
            print(json.dumps(receipt, sort_keys=True), flush=True)
    if not args.checkpoint:
        ledger = make_ledger(models, receipts)
        write_ledger(args.out, ledger)
    print(json.dumps(ledger["summary"], sort_keys=True))
    if any(r["status"] in {"timeout", "rejected"} for r in receipts):
        return 1
    return int(args.require_complete and ledger["summary"]["closed_branch_models"] != 293)


if __name__ == "__main__":
    raise SystemExit(main())
