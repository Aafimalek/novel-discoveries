"""Run and independently check the ES33 full-formula unit-propagation pilot."""
import argparse
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import subprocess

from verify_pentad import M, N, verify, verify_rup


def stage(manifest, output):
    orient = {q: k for k, q in enumerate(combinations(range(32), 3), 1)}
    vertices = (0, 10, 15, 16, 21, 31)
    additional = [orient[q] for q in combinations(vertices, 3) if 15 in q]
    cases = {}
    for cube in manifest["cubes"]:
        for index, leaf in enumerate(cube["leaves"], 1):
            key = f'{cube["bits"]}:{index}'
            literals = (*cube["root"], *leaf["path"])
            rup = leaf["rup_hints"] is not None
            cases[key] = (literals, rup)
            if not rup:
                for var in additional:
                    for decision in (-var, var):
                        cases[f"{key}:{decision}"] = ((*literals, decision), None)
    with output.open("w", encoding="ascii", newline="\n") as file:
        for key, (literals, _) in cases.items():
            print(key, *literals, 0, file=file)
    return cases


def check_rows(parent, cases, results):
    _, body = parent.read_bytes().split(b"\n", 1)
    raw = body.splitlines()

    @lru_cache(maxsize=None)
    def parent_row(i):
        tokens = tuple(map(int, raw[i - 1].split()))
        assert tokens[-1] == 0
        return tokens[:-1]

    lines = results.read_text(encoding="ascii").splitlines()
    if len(lines) != len(cases):
        raise ValueError("unexpected number of probe results")
    base_open_counts = []
    base_rup = split_rup = split_open = 0
    for (expected, (literals, prior_rup)), line in zip(cases.items(), lines, strict=True):
        name, assigned, state, *hints = line.split()
        if name != expected or not 0 <= int(assigned) <= N:
            raise ValueError(f"malformed or out-of-order result {name}")
        if state == "rup":
            ids = list(map(int, hints))
            if not ids or len(ids) != int(assigned) + 1:
                raise ValueError(f"missing hints for {name}")
            rows = {i: parent_row(i) if 1 <= i <= M else (literals[i - M - 1],)
                    for i in ids if 1 <= i <= M + len(literals)}
            verify_rup(rows, ids)
            if prior_rup is None:
                split_rup += 1
            else:
                base_rup += 1
        elif state == "open" and not hints and not prior_rup:
            if prior_rup is None:
                split_open += 1
            else:
                base_open_counts.append(int(assigned))
        else:
            raise ValueError(f"unexpected conflict result {name}")
    print(f"Existing leaves: {base_rup} RUP independently checked, {len(base_open_counts)} open.")
    print(f"Open leaves assigned {min(base_open_counts)}–{max(base_open_counts)} variables by propagation.")
    print(f"New signed probes: {split_rup} RUP and {split_open} open.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", type=Path)
    parser.add_argument("pentad", type=Path)
    parser.add_argument("probe", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir()
    cases_file = args.output / "cases.txt"
    result_file = args.output / "results.txt"
    cases = stage(verify(args.target, args.pentad), cases_file)
    with result_file.open("wb") as file:
        subprocess.run(
            ["timeout", "45", "nice", "-n", "10", args.probe.resolve(),
             args.target.resolve(), cases_file.resolve()],
            stdout=file, check=True,
        )
    for filename in (args.target, args.probe, cases_file, result_file):
        print(f"{sha256(filename.read_bytes()).hexdigest()}  {filename.name}")
    check_rows(args.target, cases, result_file)


if __name__ == "__main__":
    main()
