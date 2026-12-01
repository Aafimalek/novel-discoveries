#!/usr/bin/env python3
"""Run exact resume, ordinary-certificate and malformed-checkpoint controls."""
import argparse
from copy import deepcopy
import gzip
import json
from pathlib import Path
import subprocess
import sys

from check_sep_bb import CHECKPOINT_VERSION, verify


HERE = Path(__file__).resolve().parent


def save(path, document):
    path.write_bytes(gzip.compress(json.dumps(document).encode(), mtime=0))


def rejected(command, diagnostic):
    run = subprocess.run(command, capture_output=True, text=True, check=False)
    assert run.returncode and diagnostic in run.stderr, run
    print(f"rejected: {diagnostic}")


def frontier(node):
    if "open" in node:
        yield node
    elif "pos" in node:
        for side in ("pos", "neg"):
            yield from frontier(node[side])


def keep_exact_leaves(before, after):
    if "open" not in before:
        if "farkas" in before:
            assert before == after
        else:
            assert before["fold"] == after["fold"]
            for side in ("pos", "neg"):
                keep_exact_leaves(before[side], after[side])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("models", type=Path)
    parser.add_argument("scratch", type=Path)
    args = parser.parse_args()
    args.scratch.mkdir()
    producer = [sys.executable, "-B", str(HERE / "sep_bb_fast.py"), str(args.models)]
    checker = [sys.executable, "-I", str(HERE / "check_sep_bb.py"), str(args.models)]
    scratch = args.scratch

    def produce(*parts):
        run = subprocess.run([*producer, *map(str, parts)], text=True,
                             stdout=subprocess.PIPE, check=True, timeout=15)
        print(run.stdout.strip())
        return json.loads(run.stdout)

    cert = scratch / "resume.json.gz"
    first, second = (scratch / f"part-{n}.json.gz" for n in (1, 2))
    options = ("--close-fold", "--project-close", "--limit", 64)
    one = produce("C003", cert, *options, "--checkpoint", first)
    two = produce("C003", cert, *options, "--resume", first, "--checkpoint", second)
    assert one["status"] == two["status"] == "limit"
    assert one["stop_reason"] == two["stop_reason"] == "node_limit"
    assert one["nodes"] == two["nodes"] == 64 and not cert.exists()
    old, a = verify(args.models, first, one["checkpoint_sha256"], checkpoint=True)
    new, b = verify(args.models, second, two["checkpoint_sha256"], checkpoint=True)
    assert a["open_nodes"] and b["open_nodes"] and a["leaves"] > 0 and b["leaves"] > a["leaves"]
    assert b["leaves"] == a["leaves"] + two["leaves"]
    keep_exact_leaves(old["tree"], new["tree"])
    print(f"resume preserved {a['leaves']} exact leaves and reached {b['leaves']} exact leaves")
    rejected([*checker, str(first)], "bad tree header")
    rejected([*producer, "C003", str(cert), "--resume", str(first)], "does not match")

    bad = deepcopy(old)
    next(frontier(bad["tree"]))["open"] = False
    malformed = scratch / "malformed.json.gz"
    save(malformed, bad)
    rejected([*checker, str(malformed), "--checkpoint"], "unknown node")
    bad = deepcopy(old)
    del bad["tree"]["neg"]
    incomplete = scratch / "missing-sibling.json.gz"
    save(incomplete, bad)
    rejected([*checker, str(incomplete), "--checkpoint"], "unknown node")

    bad = deepcopy(old)
    leaf = bad["tree"]
    while "pos" in leaf:
        leaf = leaf["pos"]
    leaf["farkas"].pop()
    damaged = scratch / "damaged-farkas.json.gz"
    save(damaged, bad)
    rejected([*checker, str(damaged), "--checkpoint"], "is not a Farkas contradiction")

    stale = scratch / "stale.json.gz"
    deadline = produce("C003", cert, "--limit", 64, "--seconds", "1e-9", "--checkpoint", stale)
    _, checked = verify(args.models, stale, deadline["checkpoint_sha256"], checkpoint=True)
    assert deadline["stop_reason"] == "time_limit" and deadline["nodes"] == 0
    assert checked["open_nodes"] == 1 and checked["leaves"] == 0

    archived, original = verify(args.models, HERE / "certs" / "C003.json.gz")
    previous = archived["tree"]
    while "pos" in previous:
        previous = previous["pos"]
    previous.clear()
    previous["open"] = True
    downgraded = scratch / "one-open.json.gz"
    save(downgraded, {**archived, "checkpoint_version": CHECKPOINT_VERSION, "search_rule": "sep"})
    _, partial = verify(args.models, downgraded, checkpoint=True)
    assert partial["leaves"] == original["leaves"] - 1 and partial["open_nodes"] == 1
    final = produce("C003", cert, "--project-close", "--resume", downgraded, "--limit", 1)
    _, checked = verify(args.models, cert, final["sha256"])
    assert checked["leaves"] == original["leaves"] and final["nodes"] == final["leaves"] == 1
    assert "verified" in checked and "open_nodes" not in checked
    print(f"ordinary checker reaccepted the full {checked['leaves']}-leaf certificate")


if __name__ == "__main__":
    main()
