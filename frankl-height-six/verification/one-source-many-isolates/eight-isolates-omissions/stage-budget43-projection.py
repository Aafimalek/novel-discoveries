"""Stage the pinned projections for 43 through 45 omissions with at most one missing six."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
BUDGET = 43
NODE_SHA = "b562e015a997c613e72e2eff6082ce5ae54bbfd8eb864f26f7cfc8a74630ae76"
CPP_SHA = "b2b8d7675ea4ad07dc02edfdbdba73db592363c49139af54c1250d3ed06f171c"
REFINER_SHA = "9af2dc1a6c976e0f3b8924f3802e374ab5dce9faedcf35b23d496295ef5931ea"


def stage_file(name, output, expected, edits):
    source = (HERE / name).read_bytes().replace(b"\r\n", b"\n")
    if sha256(source).hexdigest() != expected:
        raise ValueError(f"{name} does not match its pinned source")
    for original, replacement in edits:
        if source.count(original) != 1:
            raise ValueError(f"ambiguous edit in {name}")
        source = source.replace(original, replacement)
    output.write_bytes(source)
    print(f"{sha256(source).hexdigest()}  {output.name}")


def colex_shadow(n, source_rank, family_size):
    source = sorted(combinations(range(n), source_rank), key=lambda s: sum(1 << i for i in s))
    return len({q for s in source[:family_size] for q in combinations(s, source_rank - 1)})


def independent_groups(*, budget=BUDGET, exact_exception_cap=False, shadow_and_six_caps=False):
    bounds = {}
    for t, a in product(range(6), range(budget + 1)):
        if a < colex_shadow(8, 5, t):
            continue
        a_bound = (4 * a - colex_shadow(8, 4, a)) // 3 if shadow_and_six_caps else a
        for d in range(budget - a + 1):
            incidence = 4 * d + min(t, d) if exact_exception_cap and t < 5 else 5 * d
            if incidence < 3 * a:
                continue
            if t == 5 or any(
                40 - 6 * min(t, d) - 2 * t - 2 * b - 4 * c <= 0
                for b in range(min(a, a_bound, budget - a - d) + 1) for c in range(2)
                if a + b + c + d <= budget
                and (c == 0 or (a >= 10 and d >= 10 and b >= 5 and (
                    not shadow_and_six_caps or (3 * b + 25 <= 4 * a and 4 * b + 30 <= 5 * a)
                )))
            ):
                bounds[t, a] = d
    return bounds


def excluded_one_exceptional(groups):
    result = {}
    for t, a in groups:
        if t != 1:
            continue
        minimum_b = min(
            b for b in range(a + 1) for c in range(2)
            if 40 - 6 - 2 - 2 * b - 4 * c <= 0
        )
        min_shadow = colex_shadow(8, 4, a)
        if min_shadow + 3 * minimum_b > 4 * a:
            result[a] = (min_shadow, minimum_b)
    return result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--node", type=Path, required=True)
    parser.add_argument("--budget", type=int, choices=(43, 44, 45), default=BUDGET)
    args = parser.parse_args()
    budget = args.budget
    args.output.mkdir()
    source = args.output / f"enumerate-budget{budget}.cjs"
    stage_file("enumerate-forty.cjs", source, NODE_SHA, [
        (b"[40, 41, 42].includes(budget)", f"[40, 41, 42, {budget}].includes(budget)".encode("ascii")),
        (b"[40|41|42 [T,A|--list-groups]]", f"[40|41|42|{budget} [T,A|--list-groups]]".encode("ascii")),
    ])
    stage_file("project-five-exceptional.cpp", args.output / f"project-five-exceptional-{budget}.cpp",
               CPP_SHA, [(b"budget > 42", f"budget > {budget}".encode("ascii"))])
    stage_file("refine-forty-one.py", args.output / f"refine-budget{budget}.py",
               REFINER_SHA, [(b"choices=(41, 42)", f"choices=(41, 42, {budget})".encode("ascii"))])
    supplied = subprocess.check_output([args.node, source, str(budget), "--list-groups"], timeout=10)
    rows = json.loads(supplied)
    groups = independent_groups(budget=budget)
    if len(rows) != len(groups) or {(t, a): d for t, a, d in rows} != groups:
        raise ValueError("necessary group list differs")
    coarse_path = args.output / f"budget{budget}-projection-groups.json"
    coarse_path.write_bytes(supplied)
    print(f"{sha256(supplied).hexdigest()}  {coarse_path.name}")
    print(f"{len(groups)} necessary groups; t=1 groups {sorted(a for t, a in groups if t == 1)}")
    shadow = excluded_one_exceptional(groups)
    degree_bounds = independent_groups(budget=budget, exact_exception_cap=True)
    remaining = independent_groups(budget=budget, exact_exception_cap=True, shadow_and_six_caps=True)
    print(f"One-exceptional-triple shadow exclusions (a: shadow lower bound, b lower bound): {shadow}")
    print(f"Extra group exclusions by degree: {sorted(groups.keys() - degree_bounds.keys())}")
    print(f"Group exclusions by shadow or missing-six bounds: {sorted(degree_bounds.keys() - remaining.keys())}")
    print(f"{len(remaining)} groups remain after the incidence filters")
    assert not any(t == 1 for t, _ in remaining)
    surviving = [(t, a, d) for (t, a), d in sorted(remaining.items())]
    path = args.output / f"budget{budget}-remaining-groups.json"
    path.write_bytes(json.dumps(surviving, separators=(",", ":")).encode() + b"\n")
    print(f"{sha256(path.read_bytes()).hexdigest()}  {path.name}")


if __name__ == "__main__":
    main()
