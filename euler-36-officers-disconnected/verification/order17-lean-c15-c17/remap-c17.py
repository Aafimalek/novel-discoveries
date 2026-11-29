#!/usr/bin/env python3
"""Stably order C17's clauses by length and translate input IDs back afterwards."""

import argparse
import hashlib
from pathlib import Path


PROFILES = {
    "length-stable": (
        "2add115692ca4b9fb082045cd3ce417e1f92707f906df45437381543a284f5da",
        "136d34912a91393d297485fe9bc15db9bf33ca35b08d4287881901bb8b14b3c2",
        41055, 7353649,
    ),
    "length-stable-negative": (
        "7a329e85ea862882b15eb45ba5e0ad4fa2ec2b7d42b0776b0ec1cfa58e9b9f81",
        "f90890b83cf489bbfcc3d681cf072327bea22388441097ee40039503a189e531",
        31451, 5207857,
    ),
}


def read(core):
    header, *rows = [line for line in core.read_bytes().splitlines() if line and not line.startswith(b"c")]
    if header.split() != [b"p", b"cnf", b"10646", b"11501"] or len(rows) != 11501:
        raise ValueError("unexpected C17 core header")
    return header, rows


def check(path, expected):
    with path.open("rb") as stream:
        if hashlib.file_digest(stream, "sha256").hexdigest() != expected:
            raise ValueError(f"unexpected hash for {path}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--remap", action="store_true", help="translate the directory's sorted.lrat")
    parser.add_argument("--profile", choices=PROFILES, default="length-stable")
    args = parser.parse_args()
    check(args.original, "4ba2a1c35f8a34a0a2d6669ea429ebb0bec6c735d113aca7a96213e476010e08")
    header, original = read(args.original)
    root = args.directory
    if not args.remap:
        root.mkdir()
        ordered = sorted(enumerate(original, 1), key=lambda row: len(row[1].split()))
        (root / "sorted.cnf").write_bytes(header + b"\n" + b"\n".join(row for _, row in ordered) + b"\n")
        (root / "sorted.map").write_bytes("".join(f"{i}\n" for i, _ in ordered).encode())
        check(root / "sorted.cnf", "036ba33183094aeef34fc187240ae7606ab4ff4d3f945bde88a8d7530d7d7c7b")
        check(root / "sorted.map", "4e7f5fe84c19c91d6064cc059f8a461b8b99b50a11da121e28d27ab5f5a963c7")
        return
    _, permuted = read(root / "sorted.cnf")
    indices = [int(row) for row in (root / "sorted.map").read_bytes().splitlines()]
    if sorted(indices) != list(range(1, len(original) + 1)) or permuted != [original[i - 1] for i in indices]:
        raise ValueError("core row permutation mismatch")
    sorted_sha, original_order_sha, expected_additions, expected_hints = PROFILES[args.profile]
    check(root / "sorted.lrat", sorted_sha)

    def reference(word):
        i = int(word)
        if i <= 0:
            raise ValueError("expected a positive RUP or deletion reference")
        return str(indices[i - 1]).encode() if i <= len(original) else word

    additions = hints = 0
    with (root / "sorted.lrat").open("rb") as read_stream, (root / "c17.lrat").open("xb") as write:
        for line in read_stream:
            fields = line.split()
            if fields[-1] != b"0":
                raise ValueError("unterminated LRAT line")
            if fields[1] == b"d":
                row = fields[:2] + list(map(reference, fields[2:-1]))
            else:
                mark = fields.index(b"0", 1)
                row = fields[:mark + 1] + list(map(reference, fields[mark + 1:-1]))
                additions += 1
                hints += len(row) - mark - 1
            write.write(b" ".join(row) + b" 0\n")
    if (additions, hints) != (expected_additions, expected_hints):
        raise ValueError("unexpected alternate trace dimensions")
    check(root / "c17.lrat", original_order_sha)
    print(f"{additions} additions, {hints} positive RUP hints")


if __name__ == "__main__":
    main()
