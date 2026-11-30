"""Verify the complete group ledger and all retained budget-43 rows."""
import json
import re
import subprocess
import sys
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

HERE = Path(__file__).resolve().parent
SPEC = spec_from_file_location("projection", HERE / "stage-budget43-projection.py")
projection = module_from_spec(SPEC)
SPEC.loader.exec_module(projection)

REPORTS = (
    "budget43-first-replay.log",
    "budget43-stream-replay.log",
    "budget43-stream-tail.log",
    "budget43-small-batch.log",
    "budget43-small-cached-batch.log",
)
NONEMPTY = {(3, 16): 24, (3, 17): 360, (3, 18): 180,
            (4, 17): 3, (4, 18): 107, (5, 19): 12}
WRITTEN = {(2, 14), (2, 15)}


def group_file(name):
    rows = json.loads((HERE / name).read_bytes())
    result = {(t, a): d for t, a, d in rows}
    assert len(rows) == len(result)
    return result


def receipt_groups():
    complete = {}
    for name in REPORTS:
        data = (HERE / name).read_text()
        blocks = re.split(r"^Group (\d+),(\d+):[^\n]*\n", data, flags=re.M)
        for t, a, block in zip(blocks[1::3], blocks[2::3], blocks[3::3], strict=True):
            status = re.search(r"^Projection exit (\d+)$", block, re.M)
            rows = re.search(r"^open_cases: (\d+)$", block, re.M)
            if status and status[1] == "0" and rows:
                key = int(t), int(a)
                assert key not in complete
                complete[key] = int(rows[1])
    resume = (HERE / "budget43-cached-refined.log").read_text()
    resume = resume.split("Resume exact refinement of the bounded 3,17 projection\n", 1)[1]
    assert "open_cases: 360\n" in resume
    assert re.search(r"peak_rss_kib=\d+ exit=0$", resume, re.M)
    assert (3, 17) not in complete
    complete[3, 17] = 360
    return complete


def main():
    coarse = group_file("budget43-projection-groups.json")
    remaining = group_file("budget43-remaining-groups.json")
    assert coarse == projection.independent_groups() and len(coarse) == 49
    assert remaining == projection.independent_groups(
        exact_exception_cap=True, shadow_and_six_caps=True)
    assert len(remaining) == 36 and remaining.keys() <= coarse.keys()

    complete = receipt_groups()
    assert complete.keys().isdisjoint(WRITTEN)
    assert complete.keys() | WRITTEN == remaining.keys()
    assert {g: count for g, count in complete.items() if count} == NONEMPTY
    print("49 coarse groups: 13 preliminary cuts, 2 written exclusions, "
          "28 empty refinements, 6 nonempty refinements.", flush=True)

    scripts = [
        "check-budget43-two-sixes.py",
        "check-budget43-projection-reductions.py",
        "audit43-two-fourteen.py",
        "audit43-two-fifteen.py",
        "check-budget43-three-sixteen.py",
        "exclude-budget43-three-seventeen.py",
        "exclude-budget43-final-groups.py",
        "exclude-budget43-five-nineteen.py",
    ]
    for script in scripts:
        subprocess.run([sys.executable, "-B", script], cwd=HERE, check=True)
    print(f"Budget 43: all 49 groups and {sum(NONEMPTY.values())} retained rows excluded.")


if __name__ == "__main__":
    main()
