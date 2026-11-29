#!/usr/bin/env python3
"""Recover the ordered C14 learned clause contents, without archived hints or IDs."""

import argparse
import hashlib
from pathlib import Path
import re
import tarfile


PACKET_SHA = "fa85e3a37ddd08a3697f956b58f11d7b712220357e7881d8b6544dfe39c4ad3e"
CORE_SHA = "1250abf3c7bab4709e3c5d22c4c57b0beb833052bf308092690668e7346ceb50"
LITERAL = re.compile(r"Sat\.Literal\.(pos|neg) ([0-9]+)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("global_packet", type=Path)
    parser.add_argument("core", type=Path)
    parser.add_argument("learned", type=Path, help="new ordered learned-only DIMACS output")
    args = parser.parse_args()
    if hashlib.sha256(args.global_packet.read_bytes()).hexdigest() != PACKET_SHA:
        raise SystemExit("unexpected global data archive")
    core = args.core.read_bytes()
    if hashlib.sha256(core).hexdigest() != CORE_SHA:
        raise SystemExit("unexpected sorted core")
    header, *body = core.decode("ascii").splitlines()
    if header.split() != ["p", "cnf", "10646", "8825"] or len(body) != 8825:
        raise SystemExit("unexpected sorted core shape")
    rows, block = [], 0
    with tarfile.open(args.global_packet) as packet:
        for i in range(28):
            source = packet.extractfile(f"generated/C14GlobalRows{i:02d}.lean").read().decode("ascii")
            for line in source.splitlines():
                if line.startswith("def block"):
                    if line != f"def block{block} : Array Sat.Clause := #[" or len(rows) != 128 * block:
                        raise SystemExit(f"unexpected block boundary: {line}")
                    block += 1
                if not line.startswith("  ["):
                    continue
                text = line.strip().removesuffix(",")
                if not text.endswith("]"):
                    raise SystemExit(f"unexpected clause: {line}")
                row = []
                for token in text[1:-1].split(", ") if text != "[]" else []:
                    match = LITERAL.fullmatch(token)
                    if match is None:
                        raise SystemExit(f"unexpected literal: {token}")
                    value = int(match[2]) + 1
                    row.append(value if match[1] == "pos" else -value)
                rows.append(row + [0])
    if rows[:8825] != [list(map(int, line.split())) for line in body]:
        raise SystemExit("Lean data and sorted core disagree")
    learned = rows[8825:]
    if len(learned) != 5085 or learned[-1] != [0] or any(row == [0] for row in learned[:-1]):
        raise SystemExit("unexpected learned clause sequence")
    data = "p cnf 10646 5085\n" + "".join(" ".join(map(str, row)) + "\n" for row in learned)
    with args.learned.open("xb") as out:
        out.write(data.encode("ascii"))
    print(f"learned_order sha256={hashlib.sha256(data.encode('ascii')).hexdigest()}")
    print(f"dense slot 9452 clause: {rows[9452][:-1]}")


if __name__ == "__main__":
    main()
