"""Replay and link one unit case to the formula at a given ledger index."""

import argparse
import json
from pathlib import Path

from check_support import prepare_unit
from check_kernel_blocks import check as replay
from link_ledger import check as link


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("index", type=int)
    parser.add_argument("side", type=int)
    parser.add_argument("row", type=int)
    parser.add_argument("dest", type=Path)
    parser.add_argument("--share", type=int, nargs=2, metavar=("INDEX", "STEPS"),
                        help="import a checked prefix from another linked module")
    args = parser.parse_args()
    dest = args.dest.resolve()
    proof = f"unitInput{args.index}"
    inputs = dest / proof
    inputs.mkdir(parents=True, exist_ok=True)
    _, ids, empty = prepare_unit(inputs, args.side, args.row)
    (inputs / "input-ids.json").write_bytes(json.dumps(ids).encode())
    replay(inputs / "core.cnf", inputs / "core.lrat", proof, 1, inputs / "raw.cnf", dest)
    link(args.index, inputs / "raw.cnf", ids, f"Order17_{proof}_Block0", proof, empty, dest,
         share=args.share)


if __name__ == "__main__":
    main()
