#!/usr/bin/env python3
"""Cross-check rational and integer checkers on real mixed-tree path controls."""
import argparse
from copy import deepcopy
from fractions import Fraction
import gzip
import json
from pathlib import Path
import subprocess
import sys

from check_sep_bb import CHECKPOINT_RULES, integer_row

HERE = Path(__file__).resolve().parent


def thin_to_wide_leaf(doc):
    stack = [(doc["tree"], ())]
    while stack:
        node, path = stack.pop()
        if any(key[0] == "wide_fold" for key, _ in node.get("farkas", ())):
            tree = deepcopy(node)
            for rule, form, side in reversed(path):
                sibling = "neg" if side == "pos" else "pos"
                tree = {rule: form, side: tree, sibling: {"open": True}}
            return {**doc, "tree": tree}, deepcopy(node["farkas"]), path
        if "pos" in node:
            rule = next(kind for kind in CHECKPOINT_RULES if kind in node)
            for side in ("pos", "neg"):
                stack.append((node[side], (*path, (rule, node[rule], side))))
    raise ValueError("expected a genuine wide-fold Farkas reason")


def save(path, document):
    path.write_bytes(gzip.compress(json.dumps(document).encode(), mtime=0))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("models", type=Path)
    parser.add_argument("archive", type=Path)
    parser.add_argument("reference_checker", type=Path)
    parser.add_argument("scratch", type=Path)
    args = parser.parse_args()
    args.scratch.mkdir()
    z = Fraction
    co, rhs, d = integer_row([z(2, 3), z(0), z(-5, 7)], z(1, 11))
    assert [(j, z(a, d)) for j, a in co] == [(0, z(2, 3)), (2, z(-5, 7))]
    assert z(rhs, d) == z(1, 11)
    print(f"Exact control cleared rational row denominator {d}.", flush=True)

    source = json.loads(gzip.decompress(args.archive.read_bytes()))
    thin, support, path = thin_to_wide_leaf(source)
    index = next(i for i, (key, _) in enumerate(support) if key[0] == "wide_fold")
    modes = {"original": None, "rescaled": None, "wrong-sign": "not on path",
             "wrong-key": "bad source index", "wrong-multiplier": "not a Farkas contradiction",
             "zero-multiplier": "nonpositive multiplier"}
    for mode, diagnostic in modes.items():
        doc = deepcopy(thin)
        leaf = doc["tree"]
        for _, _, side in path:
            leaf = leaf[side]
        terms = leaf["farkas"]
        if mode == "rescaled":
            for row in terms:
                row[1] = str(z(row[1]) * z(91, 143))
        elif mode == "wrong-sign":
            terms[index][0][2] *= -1
        elif mode == "wrong-key":
            terms[index][0] = ["src", 10 ** 9]
        elif mode == "wrong-multiplier":
            terms[index][1] = str(2 * z(terms[index][1]))
        elif mode == "zero-multiplier":
            terms[index][1] = "0"
        trial = args.scratch / f"{mode}.json.gz"
        save(trial, doc)
        results = [
            subprocess.run([sys.executable, "-I", str(checker), str(args.models),
                            str(trial), "--checkpoint"], capture_output=True, text=True, timeout=10)
            for checker in (args.reference_checker, HERE / "check_sep_bb.py")
        ]
        if diagnostic is None:
            assert all(r.returncode == 0 for r in results)
            assert results[0].stdout == results[1].stdout
            assert json.loads(results[0].stdout)["leaves"] == 1
        else:
            assert all(r.returncode and diagnostic in r.stderr for r in results), results
        verdict = f"reject ({diagnostic})" if diagnostic else "accept"
        print(f"{mode}: both checkers {verdict}.", flush=True)


if __name__ == "__main__":
    main()
