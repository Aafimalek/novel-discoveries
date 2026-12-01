#!/usr/bin/env python3
"""Backward-trim an LRAT proof (for example CaDiCaL --lrat output) to the lemmas used.

usage: trimlrat.py ORIGINAL.cnf PROOF.lrat OUT.lrat

Keeps exactly the additions reachable from the first empty clause through hints, in
their original order, plus all deletion lines (renumber.py drops deletions of removed
lemmas).  Rejects non-positive hints (RAT).  The output is then renumbered and checked
by renumber.py and lrat-check like a drat-trim proof.
"""

import sys
from array import array


def count_clauses(path):
    n = 0
    with open(path, "rb") as f:
        for line in f:
            if line.strip() and not line.startswith((b"c", b"p")):
                n += 1
    return n


def main():
    orig, proof, out = sys.argv[1:4]
    n = count_clauses(orig)
    index = {}            # lemma id -> position in starts
    starts = array("q")   # start of each lemma's hints in `hints`
    hints = array("q")
    empty = None
    with open(proof, "rb") as f:
        for line in f:
            fields = line.split()
            if not fields or fields[1] == b"d":
                continue
            zero = fields.index(b"0", 1)
            lid = int(fields[0])
            index[lid] = len(starts)
            starts.append(len(hints))
            for h in fields[zero + 1:-1]:
                h = int(h)
                if h <= 0:
                    raise SystemExit("RAT hint found: proof is not pure RUP")
                hints.append(h)
            if zero == 1 and empty is None:
                empty = lid
                break
    if empty is None:
        raise SystemExit("no empty clause")
    starts.append(len(hints))
    used = bytearray(len(starts))
    stack = [empty]
    used[index[empty]] = 1
    while stack:
        k = index[stack.pop()]
        for j in range(starts[k], starts[k + 1]):
            h = hints[j]
            if h > n:
                kh = index[h]
                if not used[kh]:
                    used[kh] = 1
                    stack.append(h)
    kept = 0
    with open(proof, "rb") as f, open(out, "wb") as g:
        for line in f:
            fields = line.split()
            if not fields:
                continue
            if fields[1] == b"d":
                g.write(line if line.endswith(b"\n") else line + b"\n")
                continue
            lid = int(fields[0])
            if used[index[lid]]:
                g.write(line if line.endswith(b"\n") else line + b"\n")
                kept += 1
            if lid == empty:
                break
    print(f"kept {kept} of {len(starts) - 1} additions")


if __name__ == "__main__":
    main()
