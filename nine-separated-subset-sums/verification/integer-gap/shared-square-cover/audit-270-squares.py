#!/usr/bin/env python3
"""Check post-270 integer profiles with the exact signed-square test."""
import argparse
import gzip
import json
from pathlib import Path

from replay import INPUT, audit, controls, pinned, slots_of


CHECKPOINTS = (
    ("rounds-after-162.json.gz", "b10e063a259fc9d116fdcc2f1dba5b4ac2d7b53de67e49dc8eaef81057f1e01a"),
    ("rounds-after-270.json.gz", "58d23ac7a2266cdb21414accb1b7b56d0dd18317ecfa7d65c475dcd0c2ac73d9"),
    ("rounds-after-368.json.gz", "041b610aede1cf7f2927078d1ed3da2bbee7916c0436fa2a6808797976e334b0"),
    ("rounds-after-397.json.gz", "a3e093bbc414e67ca2ac028bdc03cba5ef4b9cf5b3a97c9d3b84054c8322c4b6"),
)


def load(record):
    name, digest = record
    return json.loads(gzip.decompress(pinned(Path(__file__).with_name(name), digest)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prior", type=Path)
    parser.add_argument("--after", choices=(270, 368, 397), default=270, type=int)
    args = parser.parse_args()
    index = {270: 0, 368: 1, 397: 2}[args.after]
    previous, records = map(load, CHECKPOINTS[index:index+2])
    end = len(previous["trials"])
    if records["trials"][:end] != previous["trials"] or len(records["trials"]) != end + (2 if index == 0 else 1):
        raise ValueError("unexpected exact trial history")
    model, source = [json.loads(pinned(args.prior / path, tag)) for path, tag in INPUT]
    controls()
    for trial in records["trials"][end:]:
        result = audit(*slots_of(model, source, trial["integer_candidate"]))
        if result["exact_cover_atoms"]:
            raise ValueError(f"unexpected square cover in round {trial['round']}")
        print(json.dumps({"round": trial["round"], **result}, sort_keys=True))


if __name__ == "__main__":
    main()
