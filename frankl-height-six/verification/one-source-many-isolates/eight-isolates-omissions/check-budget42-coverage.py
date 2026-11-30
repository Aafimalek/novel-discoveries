"""Check the list of 42-budget projection groups and the closure ledger."""
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
budget = 42


def load(name):
    return json.loads((here / name).read_bytes())


def digest(name):
    return sha256((here / name).read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def grouped_bounds():
    # Complementation turns the exceptional triples' upper shadow into a
    # lower shadow of five-sets. For t >= 5, designate any five.
    colex = sorted(combinations(range(8), 5), key=lambda s: sum(1 << i for i in s))
    min_fours = [
        len({q for s in colex[:t] for q in combinations(s, 4)}) for t in range(6)
    ]
    groups = {
        (5, a): budget - a for a in range(min_fours[5], budget + 1)
        if 5 * (budget - a) >= 3 * a
    }
    for t, c, a, b, d in product(range(5), range(2), range(budget + 1), range(budget + 1), range(budget + 1)):
        if d + a + b + c > budget or 5 * d < 3 * a or b > a:
            continue
        if a < min_fours[t] or (c and (min(a, d) < 10 or b < 5)):
            continue
        # The weakest allowed lower bound chooses the most repeated holes.
        alpha = min(t, d)
        if 40 - 6 * alpha - 2 * t - 2 * b - 4 * c <= 0:
            key = (t, a)
            groups[key] = max(groups.get(key, 0), d)
    return groups


empty_hash = "37517e5f3dc66819f61f5a7bb8ace1921282415f10551d2defa5c3eb0985b570"
ledger = {(t, a): d for t, a, d in load("budget42-projection-groups.json")}
assert grouped_bounds() == ledger and len(ledger) == 45
refined = {
    (3, 17): "refined-42-3-17.json",
    (4, 17): "refined-42-4-17.json",
    (4, 18): "refined-42-4-18.json",
}
completed = set()
nonempty = set()
for kind in ("batch", "tail", "retry"):
    for line in (here / f"budget42-{kind}-summary.jsonl").read_text().splitlines():
        row = json.loads(line)
        if row["status"] != "checked":
            continue
        group = tuple(map(int, row["group"].split(",")))
        assert group in ledger and group not in completed
        completed.add(group)
        if row["open_cases"]:
            nonempty.add(group)
            assert digest(refined[group]) == row["refined_sha256"]
            assert len(load(refined[group])["open_cases"]) == row["open_cases"]
        elif row["projected_cases"] == 0:
            assert row["projected_sha256"] == empty_hash
assert nonempty == refined.keys()
assert len(completed) == 41

focus = "refined-focus42.json"
assert digest(focus) == "53dcf89b685e5199c3ce1b3b4ab8119fe891a43bab98fb6957e440ee9493ba95"
assert len(load(focus)["open_cases"]) == 18
final_stream = (here / "budget42-final-stream.log").read_text()
final_independent = (here / "budget42-final-independent.log").read_text()
assert "Running budget 42, group 5,21" in final_stream
assert f"{empty_hash}  /var/tmp/codex-frankl/stream-42-5-21.json" in final_stream
assert '"checked":50794,"unresolved":0' in final_independent
assert f"{empty_hash}  /var/tmp/codex-frankl/early-star-42-5-21.json" in final_independent

with_separate_checks = {(1, 14), (1, 15), (3, 16), (5, 21)}
assert set(ledger) - completed == with_separate_checks
print("45 groups: 41 completed by the group runner, 1 focus replay, "
      "2 shadow exclusions, and 1 group closed by two implementations.", flush=True)
for command in (
    ["replay-forty-two-structure.py"],
    ["check-budget42-one-exceptional.py"],
    ["exclude-forty-one.py", focus, "--budget-42-focus"],
    ["exclude-batch-forty-two.py"],
):
    subprocess.run([sys.executable, "-B", *command], cwd=here, check=True)
