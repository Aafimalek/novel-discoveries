#!/usr/bin/env python3
"""Build a shallow decision tree from the exact signotope clauses on five labels."""
import argparse
import hashlib
from itertools import combinations
import json
from pathlib import Path

TARGET_SHA = "7f79b4e0e4186450489292b4cf823b75b0d85e7c70cae14d4ab0fbbf61cccd95"
CANONICAL = ("0000", "0001", "0011", "0111", "1111")
QUARTET = (0, 10, 21, 31)
PENTAD = (0, 10, 16, 21, 31)
VARS = 37365
ROWS = 474144


def digest(data):
    return hashlib.sha256(data).hexdigest()


def dimacs(row):
    return " ".join(map(str, (*row, 0))).encode("ascii") + b"\n"


def signotope_packet(a, b, c, d):
    return ((-a, -d, b), (-b, -d, c), (-a, -c, b),
            (a, d, -b), (b, d, -c), (a, c, -b))


def bind_input(parent):
    data = parent.read_bytes()
    if digest(data) != TARGET_SHA:
        raise ValueError("parent is not the verified exact ES33 input")
    header, body = data.split(b"\n", 1)
    if header != b"p cnf 37365 474144" or not body.endswith(b"\n"):
        raise ValueError("invalid parent framing")
    rows = body.splitlines(keepends=True)
    if len(rows) != ROWS:
        raise ValueError("wrong parent row count")
    orientation = {triple: i for i, triple in enumerate(combinations(range(32), 3), 1)}
    packets = []
    for packet_labels in combinations(PENTAD, 4):
        ids = tuple(orientation[t] for t in combinations(packet_labels, 3))
        clauses = signotope_packet(*ids)
        wire = [dimacs(clause) for clause in clauses]
        matches = [i for i, row in enumerate(rows) if row == wire[0] and rows[i:i + 6] == wire]
        if len(matches) != 1:
            raise ValueError(f"missing or duplicate exact packet on {packet_labels}")
        packets.extend(zip(range(matches[0] + 1, matches[0] + 7), clauses, strict=True))
    quartet_vars = tuple(orientation[t] for t in combinations(QUARTET, 3))
    new_vars = tuple(orientation[t] for t in combinations(PENTAD, 3) if 16 in t)
    return body, quartet_vars, new_vars, packets


def local_conflict(initial, packets):
    assigned = {abs(x): x > 0 for x in initial}
    hints = list(range(ROWS + 1, ROWS + len(initial) + 1))
    changed = True
    while changed:
        changed = False
        for index, clause in packets:
            if any(assigned.get(abs(x)) == (x > 0) for x in clause):
                continue
            unassigned = [x for x in clause if abs(x) not in assigned]
            if not unassigned:
                return hints + [index]
            if len(unassigned) == 1:
                x, = unassigned
                assigned[abs(x)] = x > 0
                hints.append(index)
                changed = True
    return None


def stage_one(directory, bits, quartet_vars, new_vars, packets, body):
    root = tuple(x if b == "1" else -x for x, b in zip(quartet_vars, bits, strict=True))
    derived = f"p cnf {VARS} {ROWS + 4}\n".encode("ascii") + body + b"".join(dimacs((x,)) for x in root)
    (directory / f"cube-{bits}.cnf").write_bytes(derived)
    checked = []

    def visit(branch):
        hints = local_conflict(root + branch, packets)
        if hints is not None or len(branch) == len(new_vars):
            checked.append({"path": branch, "rup_hints": hints})
            return
        x = new_vars[len(branch)]
        visit(branch + (-x,))
        visit(branch + (x,))

    visit(())
    listed = "".join(
        " ".join((*map(str, leaf["path"]), "0", *(("c", "rup") if leaf["rup_hints"] else ()))) + "\n"
        for leaf in checked
    )
    (directory / f"cube-{bits}.leaves").write_text(listed, encoding="ascii", newline="\n")
    rup_count = sum(leaf["rup_hints"] is not None for leaf in checked)
    print(f"{bits}: {len(checked)} leaves, {rup_count} packet-RUP, {len(checked) - rup_count} open")
    return {"bits": bits, "root": root, "cnf_sha256": digest(derived),
            "leaves_sha256": digest(listed.encode("ascii")), "leaves": checked}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parent", type=Path)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    body, quartet_vars, new_vars, packets = bind_input(args.parent)
    args.directory.mkdir()
    data = {"parent_sha256": TARGET_SHA, "pentad": PENTAD, "quartet_vars": quartet_vars,
            "new_vars": new_vars, "packet_rows": packets, "cubes": [
                stage_one(args.directory, bits, quartet_vars, new_vars, packets, body)
                for bits in CANONICAL
            ]}
    (args.directory / "manifest.json").write_text(json.dumps(data, indent=2) + "\n",
                                                  encoding="ascii", newline="\n")


if __name__ == "__main__":
    main()
