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
    args = parser.parse_args()
    dest = args.dest.resolve()
    dest.mkdir(parents=True, exist_ok=True)
    _, ids, empty = prepare_unit(dest, args.side, args.row)
    (dest / "input-ids.json").write_bytes(json.dumps(ids).encode())
    proof = f"unitInput{args.index}"
    replay(dest / "core.cnf", dest / "core.lrat", proof, 1, dest / "raw.cnf", dest)
    link(args.index, dest / "raw.cnf", ids, f"Order17_{proof}_Block0", proof, empty, dest)


if __name__ == "__main__":
    main()
