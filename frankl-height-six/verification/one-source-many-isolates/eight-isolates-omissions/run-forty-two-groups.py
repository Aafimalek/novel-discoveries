#!/usr/bin/env python3
"""Finish individual budget-42 projection groups under a shared wall-clock cap."""
import argparse
import hashlib
import json
from pathlib import Path
import resource
import subprocess
import sys
from time import monotonic

NODE_SHA = "d931c649850ffa7155b8ceffb400dc916ef325866e509cc52ae36e33e8fbb9a9"
MEMORY_LIMIT = 2_500_000 * 1024


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def run_group(command, projected, refined, log, refine_source, deadline):
    with log.open("x", encoding="ascii", newline="\n") as journal:
        try:
            with projected.open("xb") as output:
                proc = subprocess.run(command, stdout=output, stderr=journal, check=False,
                                      timeout=max(0.01, deadline - monotonic()))
            if proc.returncode != 0:
                return {"status": "enumeration_failed", "exit": proc.returncode}
            proc = subprocess.run(["nice", "-n", "10", sys.executable, "-B", refine_source,
                                   projected, refined, "--budget", "42"],
                                  stdout=journal, stderr=subprocess.STDOUT, check=False,
                                  timeout=max(0.01, deadline - monotonic()))
            if proc.returncode != 0:
                return {"status": "refinement_failed", "exit": proc.returncode}
        except subprocess.TimeoutExpired:
            return {"status": "timeout"}
    result = json.loads(refined.read_bytes())
    return {"status": "checked", "projected_sha256": sha(projected), "refined_sha256": sha(refined),
            "projected_cases": result["projected_cases"],
            "exact_choices": result["feasible_five_six_choices"],
            "open_cases": len(result["open_cases"])}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--node", type=Path, required=True)
    parser.add_argument("--seconds", type=int, choices=range(1, 91), default=90, metavar="1..90")
    parser.add_argument("--group-seconds", type=int, choices=range(1, 31), default=14, metavar="1..30")
    parser.add_argument("--first", nargs="+", default=[])
    parser.add_argument("--skip", nargs="+", default=[])
    args = parser.parse_args()

    node = args.node.resolve()
    if sha(node) != NODE_SHA:
        raise ValueError("unexpected pinned Linux Node.js binary")
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY_LIMIT, MEMORY_LIMIT))
    sources = Path(__file__).resolve().parent
    enum = sources / "enumerate-forty.cjs"
    command = ["nice", "-n", "10", node, "--max-old-space-size=256", enum, "42"]
    stop = monotonic() + args.seconds
    groups = json.loads(subprocess.check_output([*command, "--list-groups"],
                                                timeout=args.seconds))
    choices = [f"{t},{a}" for t, a, _ in sorted(groups)]
    if not set(args.first + args.skip) <= set(choices):
        raise ValueError("unknown projection group")
    order = list(dict.fromkeys(args.first + choices))

    args.out.mkdir()
    with (args.out / "summary.jsonl").open("x", encoding="ascii", newline="\n") as summary:
        for index, group in enumerate(order):
            if group in args.skip:
                continue
            if monotonic() >= stop:
                print(f"overall cap reached before group {group}; later groups remain untested")
                break
            prefix = args.out / f"group-{group.replace(',', '-')}"
            begin = monotonic()
            result = run_group([*command, group], prefix.with_suffix(".projected.json"),
                               prefix.with_suffix(".refined.json"), prefix.with_suffix(".log"),
                               sources / "refine-forty-one.py", min(stop, begin + args.group_seconds))
            record = {"group": group, "seconds": round(monotonic() - begin, 3), **result}
            line = json.dumps(record, separators=(",", ":"))
            summary.write(line + "\n")
            summary.flush()
            print(line, flush=True)


if __name__ == "__main__":
    main()
