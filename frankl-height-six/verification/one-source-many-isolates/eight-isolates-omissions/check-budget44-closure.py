"""Replay the budget-44 group ledger and the exact written-proof checks."""
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
SPEC = spec_from_file_location("projection", HERE / "stage-budget43-projection.py")
projection = module_from_spec(SPEC)
SPEC.loader.exec_module(projection)
REPORTS = ("budget44-first.log", "budget44-second.log", "budget44-high.log")
WRITTEN = {(2, 14), (2, 15)}
NONEMPTY = {(3, 16): 30, (3, 17): 702, (3, 18): 3258, (3, 19): 255,
            (4, 17): 4, (4, 18): 199, (4, 19): 954, (5, 19): 14, (5, 20): 120}


def read_groups(name):
    entries = json.loads((HERE / name).read_bytes())
    bounds = {(t, a): d for t, a, d in entries}
    assert len(bounds) == len(entries)
    return bounds


def recorded_groups():
    rows = {}
    for name in REPORTS:
        record = (HERE / name).read_text()
        groups = re.split(r"^Group (\d+),(\d+):[^\n]*\n", record, flags=re.M)
        for t, a, block in zip(groups[1::3], groups[2::3], groups[3::3], strict=True):
            assert "Projection exit 0\n" in block
            if name != "budget44-high.log":
                assert "Refinement exit 0\n" in block
            key = int(t), int(a)
            assert key not in rows
            rows[key] = int(re.search(r"^open_cases: (\d+)$", block, re.M)[1])
    return rows


def main():
    coarse = read_groups("budget44-projection-groups.json")
    filtered = read_groups("budget44-remaining-groups.json")
    assert len(coarse) == 53 and coarse == projection.independent_groups(budget=44)
    assert len(filtered) == 39 and filtered == projection.independent_groups(
        budget=44, exact_exception_cap=True, shadow_and_six_caps=True
    )
    rows = recorded_groups()
    assert WRITTEN.isdisjoint(rows) and WRITTEN | rows.keys() == filtered.keys()
    assert {key: count for key, count in rows.items() if count} == NONEMPTY
    print("53 coarse groups: 14 preliminary cuts, 2 written exclusions, "
          "28 empty refinements, and 9 nonempty refinements.", flush=True)
    for script in (
        "check-budget44-initial.py",
        "check-budget44-two-sixes.py",
        "check-budget44-present-four.py",
        "audit43-two-fourteen.py",
        "audit43-two-fifteen.py",
        "check-budget43-three-sixteen.py",
        "check-budget44-first.py",
        "exclude-budget44-residuals.py",
    ):
        subprocess.run([sys.executable, "-B", script], cwd=HERE, check=True)
    print(f"Budget 44: all 53 groups and {sum(NONEMPTY.values())} retained rows excluded.")


if __name__ == "__main__":
    main()
