#!/usr/bin/env python3
"""Check and project the separate 712-hint C14 dense-slot-9452 step."""

import argparse
import hashlib
from pathlib import Path


def read_checked(path, expected):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != expected:
        raise SystemExit(f"unexpected hash: {path}")
    return data


def line(fields):
    return " ".join(map(str, fields)) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate_directory", type=Path)
    args = parser.parse_args()
    directory = args.certificate_directory
    proof = read_checked(directory / "separate.lrat",
                         "87909781aa24e6dad6d4b9dc1fe73d23257170b025bcd898a6dddb535bd1cd73")
    core = read_checked(directory / "separate.cnf",
                        "1250abf3c7bab4709e3c5d22c4c57b0beb833052bf308092690668e7346ceb50")
    rows = {i: list(map(int, row.split()))[:-1] for i, row in enumerate(core.splitlines()[1:], 1)}
    for raw in proof.splitlines():
        row_id, *tokens = map(int, raw.split())
        zero = tokens.index(0)
        literals, hints = tokens[:zero], tokens[zero + 1:-1]
        if row_id == 9453:
            break
        rows[row_id] = literals
    else:
        raise SystemExit("missing dense slot 9452")
    if len(hints) != 712 or len(set(hints)) != 712:
        raise SystemExit("unexpected alternate hint count or duplicate hints")
    falsified = set(literals)
    for i, hint in enumerate(hints, 1):
        unknown = [lit for lit in rows[hint] if lit not in falsified]
        if i == len(hints) and not unknown:
            break
        if len(unknown) != 1 or -unknown[0] in falsified:
            raise SystemExit(f"invalid independent RUP replay at hint {i}")
        falsified.add(-unknown[0])
    else:
        raise SystemExit("missing terminal conflict")
    cnf = "p cnf 10646 712\n" + "".join(line(rows[hint] + [0]) for hint in hints)
    lrat = line([713] + literals + [0] + list(range(1, 713)) + [0])
    for name, text in (("frontier.cnf", cnf), ("frontier.lrat", lrat)):
        data = text.encode("ascii")
        with (directory / name).open("xb") as out:
            out.write(data)
        print(f"{hashlib.sha256(data).hexdigest()} {name}")
    print("verified ordered RUP; all premises come from earlier dense slots")


if __name__ == "__main__":
    main()
