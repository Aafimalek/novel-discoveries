#!/usr/bin/env python3
"""Extract the clauses an LRAT proof uses and renumber the proof onto them.

usage: renumber.py ORIGINAL.cnf PROOF.lrat CORE.cnf CORE.lrat

The core keeps the original clauses verbatim (same literal order) and in their
original relative order.  Learned clause IDs follow the core.  Deletions of
unused original clauses are dropped.  The proof must be pure RUP (positive hints).
"""

import sys


def read_cnf(path):
    rows = []
    with open(path, "rb") as f:
        for line in f:
            if not line.strip() or line.startswith(b"c") or line.startswith(b"p"):
                continue
            fields = line.split()
            assert fields[-1] == b"0" and b"0" not in fields[:-1]
            rows.append(b" ".join(fields[:-1]))
    return rows


def main():
    orig, proof, core_out, lrat_out = sys.argv[1:5]
    rows = read_cnf(orig)
    n = len(rows)
    used = set()
    with open(proof, "rb") as f:
        for line in f:
            fields = line.split()
            if fields[1] == b"d":
                continue
            zero = fields.index(b"0", 1)
            for h in fields[zero + 1:-1]:
                h = int(h)
                if h <= 0:
                    raise SystemExit("RAT hint found: proof is not pure RUP")
                if h <= n:
                    used.add(h)
    core = sorted(used)
    new = {old: i for i, old in enumerate(core, 1)}
    nvars = 0
    for old in core:
        for lit in rows[old - 1].split():
            nvars = max(nvars, abs(int(lit)))
    with open(core_out, "wb") as f:
        f.write(b"p cnf %d %d\n" % (nvars, len(core)))
        for old in core:
            f.write(rows[old - 1] + b" 0\n")
    next_id = len(core)
    additions = 0
    with open(proof, "rb") as f, open(lrat_out, "wb") as g:
        for line in f:
            fields = line.split()
            if fields[1] == b"d":
                ids = [new[int(x)] for x in fields[2:-1] if int(x) in new]
                if ids:
                    g.write(b"%d d %s 0\n" % (next_id, b" ".join(b"%d" % x for x in ids)))
                continue
            zero = fields.index(b"0", 1)
            old_id = int(fields[0])
            assert old_id > n
            next_id += 1
            additions += 1
            new[old_id] = next_id
            lits = fields[1:zero]
            hints = [b"%d" % new[int(h)] for h in fields[zero + 1:-1]]
            g.write(b"%d %s0 %s 0\n" % (next_id, b"".join(l + b" " for l in lits), b" ".join(hints)))
            if not lits:
                break
    print(f"core {len(core)} of {n} clauses; {additions} additions")


if __name__ == "__main__":
    main()
