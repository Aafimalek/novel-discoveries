#!/usr/bin/env python3
"""Compare exact producer support arithmetic on pinned certificate leaves."""
import argparse
import ast
from fractions import Fraction
import gzip
from hashlib import sha256
import json
import math
from pathlib import Path
import sys
from time import perf_counter

from check_sep_bb import MODELS_SHA
from close_fold import inequality as close_row
from wide_fold import inequality as wide_row
from wide_projection import WideProjection


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "anchor-separation"))
import exactlp  # noqa: E402


def load_arithmetic(path, names):
    body = ast.parse(path.read_text(encoding="utf-8")).body
    selected = [node for node in body if isinstance(node, ast.FunctionDef) and node.name in names]
    assert len(selected) == len(names)
    namespace = {"F": Fraction, "math": math, "exactlp": exactlp}
    exec(compile(ast.Module(body=selected, type_ignores=[]), str(path), "exec"), namespace)
    return namespace


def rows_and_hints(model, archive, project):
    document = json.loads(gzip.decompress(archive.read_bytes()))
    source = [([int(x) for x in a], int(b)) for a, b in model["rows"]]
    projection = WideProjection(source) if project else None
    stem = tuple((("src", i), row) for i, row in enumerate(source))
    stack = [(document["tree"], stem)]
    branches = {
        "sep": lambda c, sign: ([-sign * a for a in c], -1),
        "fold": close_row,
        "wide_fold": wide_row,
    }
    while stack:
        node, path = stack.pop()
        if "farkas" in node:
            keys = {(key[0], tuple(key[1]), key[2]) if len(key) == 3 else tuple(key)
                    for key, _ in node["farkas"]}
            rows = [projection.project_row(row) if projection else row for _, row in path]
            indices = [i for i, (key, _) in enumerate(path)
                       if key in keys and (any(rows[i][0]) or rows[i][1])]
            yield rows, indices
        elif "pos" in node:
            rule = next(kind for kind in branches if kind in node)
            c = tuple(node[rule])
            for name, sign in (("pos", 1), ("neg", -1)):
                stack.append((node[name], (*path, ((rule, c, sign), branches[rule](c, sign)))))


def compare(label, cases, old, new):
    start = perf_counter()
    old_results = [old["solve_support"](rows, hint) for rows, hint in cases]
    old_seconds = perf_counter() - start
    start = perf_counter()
    new_results = [new["solve_support"](rows, hint) for rows, hint in cases]
    new_seconds = perf_counter() - start
    assert new_results == old_results
    accepted = sum(result is not None for result in new_results)
    print(f"{label}: {len(cases)} exact comparisons, {accepted} supports, "
          f"{old_seconds:.4f}s rational, {new_seconds:.4f}s integer.", flush=True)
    return accepted


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("models", type=Path)
    parser.add_argument("wide_archive", type=Path)
    parser.add_argument("reference_producer", type=Path)
    args = parser.parse_args()
    source = args.models.read_bytes()
    assert sha256(source).hexdigest() == MODELS_SHA
    assert sha256(args.reference_producer.read_bytes()).hexdigest() == (
        "b86405790672ca63e2f60907230be1fb2b1c9375518aaec743e9aa06cbf46030"
    )
    models = {d["id"]: d for d in json.loads(source)["duties"]}
    old = load_arithmetic(args.reference_producer, {"solve_support"})
    new = load_arithmetic(HERE / "sep_bb_fast.py", {"solve_support", "check_support"})
    close_archive = HERE / "certs" / "C003.json.gz"
    for file, expected in (
        (close_archive, "f89ee2943baa56c152eac03249998915c1b1cf6f40b3fe07b1685bd7a8adf458"),
        (args.wide_archive, "db22ab4cd0ddd1af60565bf1a78c2f8ce46002a5b264b9b74d2f38a1979c2236"),
    ):
        assert sha256(file.read_bytes()).hexdigest() == expected
    for label, archive, project in (
        ("C003", close_archive, False), ("W039-low45", args.wide_archive, True),
    ):
        cases = list(rows_and_hints(models[label], archive, project))
        assert cases and compare(label, cases, old, new) == len(cases)
    synthetic = [([2, 0], -2), ([-3, 0], -1), ([0, 1], 4)]
    hints = [[], [0], [0, 1], [1, 0], [0, 1, 2], [0, 0], [0, 1, 2, 2]]
    assert compare("Synthetic", [(synthetic, hint) for hint in hints], old, new) == 3
    check_support = new["check_support"]
    support = new["solve_support"](synthetic, [0, 1])
    assert check_support(synthetic, 2, support)
    assert check_support(synthetic, 2, {i: weight * Fraction(91, 143) for i, weight in support.items()})
    assert not check_support(synthetic, 2, {0: -support[0], 1: support[1]})
    assert not check_support(synthetic, 2, {0: support[0] * 2, 1: support[1]})
    print("Positive rational rescaling accepted, sign and weight mutations rejected.", flush=True)


if __name__ == "__main__":
    main()
