"""Stage the pinned 43-omission projections and check their necessary group list."""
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
REFINER_SHA = "0176ff320260a159489fb0bdf4c86533a3b293f2958831478503a5345e0f3ebd"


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


def independent_groups(*, exact_exception_cap=False, shadow_and_six_caps=False):
    bounds = {}
    for t, a in product(range(6), range(BUDGET + 1)):
        if a < colex_shadow(8, 5, t):
            continue
        a_bound = (4 * a - colex_shadow(8, 4, a)) // 3 if shadow_and_six_caps else a
        for d in range(BUDGET - a + 1):
            incidence = 4 * d + min(t, d) if exact_exception_cap and t < 5 else 5 * d
            if incidence < 3 * a:
                continue
            if t == 5 or any(
                40 - 6 * min(t, d) - 2 * t - 2 * b - 4 * c <= 0
                for b in range(min(a, a_bound, BUDGET - a - d) + 1) for c in range(2)
                if a + b + c + d <= BUDGET
                and (c == 0 or (a >= 10 and d >= 10 and b >= 5
                                and (not shadow_and_six_caps or 3 * b + 25 <= 4 * a)))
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
    args = parser.parse_args()
    args.output.mkdir()
    source = args.output / "enumerate-budget43.cjs"
    stage_file("enumerate-forty.cjs", source, NODE_SHA, [
        (b"[40, 41, 42].includes(budget)", b"[40, 41, 42, 43].includes(budget)"),
        (b"[40|41|42 [T,A|--list-groups]]", b"[40|41|42|43 [T,A|--list-groups]]"),
    ])
    stage_file("project-five-exceptional.cpp", args.output / "project-five-exceptional-43.cpp",
               CPP_SHA, [(b"budget > 42", b"budget > 43")])
    stage_file("refine-forty-one.py", args.output / "refine-budget43.py",
               REFINER_SHA, [(b"choices=(41, 42)", b"choices=(41, 42, 43)")])
    supplied = subprocess.check_output([args.node, source, "43", "--list-groups"], timeout=10)
    rows = json.loads(supplied)
    groups = independent_groups()
    if len(rows) != len(groups) or {(t, a): d for t, a, d in rows} != groups:
        raise ValueError("necessary group list differs")
    (args.output / "budget43-projection-groups.json").write_bytes(supplied)
    print(f"{sha256(supplied).hexdigest()}  budget43-projection-groups.json")
    print(f"{len(groups)} necessary groups; t=1 groups {sorted(a for t, a in groups if t == 1)}")
    shadow = excluded_one_exceptional(groups)
    degree_bounds = independent_groups(exact_exception_cap=True)
    remaining = independent_groups(exact_exception_cap=True, shadow_and_six_caps=True)
    print(f"One-exceptional-triple shadow exclusions (a: shadow lower bound, b lower bound): {shadow}")
    print(f"Extra group exclusions by degree: {sorted(groups.keys() - degree_bounds.keys())}")
    print(f"Group exclusions by shadow or missing-six bounds: {sorted(degree_bounds.keys() - remaining.keys())}")
    print(f"{len(remaining)} groups remain after the incidence filters")
    assert not any(t == 1 for t, _ in remaining)
    surviving = [(t, a, d) for (t, a), d in sorted(remaining.items())]
    path = args.output / "budget43-remaining-groups.json"
    path.write_bytes(json.dumps(surviving, separators=(",", ":")).encode() + b"\n")
    print(f"{sha256(path.read_bytes()).hexdigest()}  {path.name}")


if __name__ == "__main__":
    main()
