#!/usr/bin/env python3
"""Pin the 270-cut checkpoint before a bounded new solve, or audit its output."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
CHECKPOINTS = (
    ("rounds-after-162.json.gz", "b10e063a259fc9d116fdcc2f1dba5b4ac2d7b53de67e49dc8eaef81057f1e01a", 270),
    ("rounds-after-270.json.gz", "58d23ac7a2266cdb21414accb1b7b56d0dd18317ecfa7d65c475dcd0c2ac73d9", 368),
    ("rounds-after-368.json.gz", "041b610aede1cf7f2927078d1ed3da2bbee7916c0436fa2a6808797976e334b0", 397),
    ("rounds-after-397.json.gz", "a3e093bbc414e67ca2ac028bdc03cba5ef4b9cf5b3a97c9d3b84054c8322c4b6", 451),
)


def read_gzip_json(path, expected):
    blob = path.read_bytes()
    if hashlib.sha256(blob).hexdigest() != expected:
        raise ValueError(f"unexpected SHA-256 for {path}")
    return json.loads(gzip.decompress(blob))


def restore_json(path, target, expected):
    data = path.read_bytes().replace(b"\r\n", b"\n")
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(f"unexpected SHA-256 for {path}")
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(data)
    return target


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prior", type=Path)
    parser.add_argument("out", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--audit", type=Path)
    mode.add_argument("--from-368", dest="through", action="store_const", const=368)
    mode.add_argument("--from-397", dest="through", action="store_const", const=397)
    mode.add_argument("--from-451", dest="through", action="store_const", const=451)
    parser.set_defaults(through=270)
    parser.add_argument("--seconds", type=float, default=25)
    parser.add_argument("--rounds", type=int, default=2)
    args = parser.parse_args()
    old = read_gzip_json(
        ROOT / "shared-delta-multicut/rounds.json.gz",
        "2411b3cad64e79c3994d90c948c52f10ff4c127b9ab067996d3d1573f24ecc84",
    )
    checkpoint = old
    for name, digest, row_count in CHECKPOINTS:
        if row_count > args.through:
            break
        extension = read_gzip_json(HERE / name, digest)
        # The 162-row archive relabels the two old solve rounds as seeds, so
        # (as in the pre-397 version of this script) only its cuts extend the
        # original archive; later checkpoints must extend cuts and trials.
        same_trials = (checkpoint is old
                       or extension["trials"][:len(checkpoint["trials"])] == checkpoint["trials"])
        if (len(extension["cuts"]) != row_count or extension["cuts"][:len(checkpoint["cuts"])] != checkpoint["cuts"]
                or not same_trials):
            raise ValueError(f"{name} does not extend the previous exact checkpoint")
        checkpoint = extension
    with tempfile.TemporaryDirectory() as folder:
        temp = Path(folder)
        earlier = restore_json(ROOT / "all-top-flip/checked/candidate.json", temp / "candidate.json",
                               "68557dfdfd9b80c08b23437f223f2913582c0461046fb593786fd1d64c9e2809")
        seeds = [
            restore_json(ROOT / "shared-delta-support/checked/result.json", temp / "first/result.json",
                         "e2e677e45e562956f1595f615d8c915418c7d6ff372651bcbc91257ba7f5a4e6"),
            restore_json(ROOT / "shared-delta-matching-cuts/candidate-after-cut-192.json", temp / "second/result.json",
                         "0a8144d66ce05e5915623535ebf32ecb73bcfdcac958a9d94d08bb44d9254387"),
        ]
        for prior_trial in old["trials"][2:]:
            candidate = temp / f"candidate-{prior_trial['round']}.json"
            candidate.write_text(json.dumps({"integers": prior_trial["integer_candidate"]}), encoding="utf-8")
            seeds.append(candidate)
        args_list = [sys.executable, str(ROOT / "shared-delta-multicut/replay.py"),
                     str(args.prior), str(earlier), str(args.out)]
        for seed in seeds:
            args_list.extend(("--seed", str(seed)))
        if args.audit:
            with gzip.open(args.audit, "rt", encoding="utf-8") as audit:
                extension = json.load(audit)
            if (extension["cuts"][:270] != checkpoint["cuts"]
                    or extension["trials"][:len(checkpoint["trials"])] != checkpoint["trials"]):
                raise ValueError("the audit archive does not extend the exact 270-cut checkpoint")
            prior = temp / "audit.json"
            prior.write_text(json.dumps(extension), encoding="utf-8")
            args_list.extend(("--audit", str(prior)))
        else:
            import numpy
            import scipy
            prior = temp / "checkpoint.json"
            prior.write_text(json.dumps(checkpoint), encoding="utf-8")
            print(f"SciPy {scipy.__version__}, NumPy {numpy.__version__}, threads 1, "
                  f"{args.rounds} rounds of up to {args.seconds:g}s", flush=True)
            args_list.extend(("--resume-audit", str(prior), "--solve",
                              "--seconds", str(args.seconds), "--rounds", str(args.rounds)))
        subprocess.run(args_list, check=True)


if __name__ == "__main__":
    main()
