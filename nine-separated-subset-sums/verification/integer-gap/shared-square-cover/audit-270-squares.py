#!/usr/bin/env python3
"""Check the two new integer profiles with the exact signed-square test."""
import argparse
import gzip
import json
from pathlib import Path

from replay import INPUT, audit, controls, pinned, slots_of


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prior", type=Path)
    args = parser.parse_args()
    archive = Path(__file__).with_name("rounds-after-270.json.gz")
    digest = "58d23ac7a2266cdb21414accb1b7b56d0dd18317ecfa7d65c475dcd0c2ac73d9"
    records = json.loads(gzip.decompress(pinned(archive, digest)))
    checkpoint = Path(__file__).with_name("rounds-after-162.json.gz")
    prior_digest = "b10e063a259fc9d116fdcc2f1dba5b4ac2d7b53de67e49dc8eaef81057f1e01a"
    previous = json.loads(gzip.decompress(pinned(checkpoint, prior_digest)))
    end = len(previous["trials"])
    if records["trials"][:end] != previous["trials"] or len(records["trials"]) != end + 2:
        raise ValueError("expected exactly two new trials")
    model, source = [json.loads(pinned(args.prior / path, tag)) for path, tag in INPUT]
    controls()
    for trial in records["trials"][end:]:
        result = audit(*slots_of(model, source, trial["integer_candidate"]))
        if result["exact_cover_atoms"]:
            raise ValueError(f"unexpected square cover in round {trial['round']}")
        print(json.dumps({"round": trial["round"], **result}, sort_keys=True))


if __name__ == "__main__":
    main()
