"""Turn LEAVES.txt + conquer results into a compose_lrat.py tree file.

Usage: make_tree.py LEAVES.txt OUTDIR [RUPLEAVES.txt] > TREE.txt

Every leaf of LEAVES.txt must have a checked LRAT in OUTDIR/lrat/leafN.lrat.gz
(results.jsonl "checked": "both"). Optional RUPLEAVES.txt lists extra leaves
("<lits> 0") whose negation follows from the parent by unit propagation.
Exits nonzero, naming the open leaves, if any leaf lacks a checked proof.
"""
import json
import os
import sys


def main():
    leaves, outdir = sys.argv[1], sys.argv[2]
    done = {}
    with open(os.path.join(outdir, "results.jsonl")) as f:
        for line in f:
            r = json.loads(line)
            if r["checked"] == "both":
                done[r["leaf"]] = r["cube"]
    open_leaves = []
    n = 0
    with open(leaves) as f:
        for line in f:
            if not line.strip():
                continue
            n += 1
            lits = line.split(" 0")[0].split()
            if n not in done:
                open_leaves.append(n)
                continue
            assert done[n].split() == lits, (n, done[n], lits)
            print("lrat", os.path.join(outdir, "lrat", "leaf%d.lrat.gz" % n), *lits, 0)
    if len(sys.argv) > 3:
        with open(sys.argv[3]) as f:
            for line in f:
                if line.strip():
                    print("rup", *line.split(" 0")[0].split(), 0)
    if open_leaves:
        sys.exit("open leaves: %s" % open_leaves)


if __name__ == "__main__":
    main()
