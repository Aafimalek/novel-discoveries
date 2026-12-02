"""Verify the archived fit rows, published ephemeris scores and artifact hashes."""
from collections import Counter
from hashlib import sha256
import json
from math import isclose
from pathlib import Path
from statistics import mean, median

ROOT = Path(__file__).resolve().parent
for line in (ROOT / "SHA256SUMS.txt").read_text().splitlines():
    expected, name = line.split("  ", 1)
    assert sha256((ROOT / name).read_bytes()).hexdigest() == expected, name

fits = json.loads((ROOT / "limb-darkened-results.json").read_bytes())
published = json.loads((ROOT / "published-forecast-results.json").read_bytes())
training = {2, 28, 29, 69, 96}
test = {103, 105, 106}
counts = Counter((r["cadence"], r["sector"] in test) for r in fits["times"])
assert counts[120, False] == 78 and counts[120, True] == 42 and counts[20, True] == 43
index = {(r["cadence"], r["epoch"]): r for r in fits["times"]}
assert len(index) == len(fits["times"])
expected = {120: (42, 9.51, 37.60, 38.04), 20: (43, 20.31, 39.99, 40.51)}
for cadence, (n, control, light_time_rms, decay_rms) in expected.items():
    stats = fits["comparisons"][str(cadence)]
    control_rows = stats["published_96_residuals"]
    assert len(control_rows) == stats["published_96_count"] == 15
    assert isclose(mean(v*v for v in control_rows)**.5, control, abs_tol=.005)
    for model, rms in (("light_time", light_time_rms), ("decay", decay_rms)):
        record = published[model]["heldout"][str(cadence)]
        rows = record["rows"]
        assert len(rows) == record["all"]["count"] == n
        assert {r["sector"] for r in rows} == test
        assert isclose(mean(r["residual_seconds"]**2 for r in rows)**.5, rms, abs_tol=.005)
        assert all(index[cadence, r["epoch"]]["sector"] == r["sector"] for r in rows)
    assert all(r["sector"] in training | test for r in fits["times"])
light, decay = [published[model]["heldout"]["120"]["rows"] for model in ("light_time", "decay")]
assert [r["epoch"] for r in light] == [r["epoch"] for r in decay]
gap = [abs(a["residual_seconds"] - b["residual_seconds"]) for a, b in zip(light, decay)]
assert isclose(median(gap), 1.85, abs_tol=.005) and isclose(max(gap), 3.12, abs_tol=.005)
diffs = fits["fast_minus_slow_holdout_seconds"]
assert len(diffs) == 42 and isclose(median(abs(d) for d in diffs), 14.04, abs_tol=.005)
print("VERIFIED: artifact hashes, 15 published reference times, 42/43 held-out fits, and both published forecasts")
