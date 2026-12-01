#!/usr/bin/env python3
"""Write the CNF of one case of a split: gen.py formula + lemma clauses + cube units.

usage: case.py SIZE M OUT.cnf [--cube INTS] [--lemma NAME:INTS ...] [-- gen.py options]

A lemma NAME:INTS adds the clause of the negated literals INTS (the negated cube of case
NAME, proved valid by its own refutation); --cube INTS adds one unit clause per literal.
The Lean checker of the case (stage.py --cube/--lemma) accepts exactly these extra rows.
"""
import argparse
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen  # noqa: E402


def ints(text):
    return [int(x) for x in text.replace(",", " ").split()] if text else []


def main():
    argv = sys.argv[1:]
    extra = []
    if "--" in argv:
        k = argv.index("--")
        argv, extra = argv[:k], argv[k + 1:]
    ap = argparse.ArgumentParser()
    ap.add_argument("size", type=int)
    ap.add_argument("m", type=int)
    ap.add_argument("out")
    ap.add_argument("--cube", default="")
    ap.add_argument("--lemma", action="append", default=[])
    ap.add_argument("--pins", default="", help="unit clauses checked by chkPin (SmallIsoPin)")
    args = ap.parse_args(argv)
    g = argparse.ArgumentParser()
    for flag in ("--rect", "--cand", "--match", "--t5", "--coord-sort", "--anchor-sym",
                 "--min-highs", "--all-thr", "--no-sort", "--no-anchor-sort"):
        g.add_argument(flag, action="store_true")
    o = g.parse_args(extra)
    nv, rows, fams = gen.build(args.size, args.m, not o.no_sort, o.rect, not o.no_anchor_sort,
                               o.cand, match=o.match, t5=o.t5, coord_sort=o.coord_sort,
                               anchor_sym=o.anchor_sym, min_highs=o.min_highs,
                               all_thr=o.all_thr)
    for spec in args.lemma:
        _, c = spec.split(":", 1)
        rows.append([-x for x in ints(c)])
        fams.append("lemma")
    for x in ints(args.pins):
        rows.append([x])
        fams.append("pin")
    for x in ints(args.cube):
        rows.append([x])
        fams.append("cube")
    with open(args.out, "w", newline="\n") as f:
        f.write(f"p cnf {nv} {len(rows)}\n")
        for r in rows:
            f.write(" ".join(map(str, r)) + " 0\n")
    from collections import Counter
    print(args.out, nv, len(rows), dict(Counter(fams)))


if __name__ == "__main__":
    main()
