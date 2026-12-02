"""Check artifact hashes and recompute reported summaries from the saved site rows."""
from hashlib import sha256
import json
from math import isclose
from pathlib import Path
from statistics import mean, median

ROOT = Path(__file__).resolve().parent
for line in (ROOT / "SHA256SUMS.txt").read_text().splitlines():
    expected, name = line.split("  ", 1)
    assert sha256((ROOT / name).read_bytes()).hexdigest() == expected, name

trends = json.loads((ROOT / "matched-phenology-results.json").read_bytes())
effort = json.loads((ROOT / "visit-removal-results.json").read_bytes())
expected_counts = {
    "Anthocharis cardamines": (218, 49, True),
    "Callophrys rubi": (62, 17, False),
    "Erynnis tages": (81, 15, False),
}
margin = trends["working_tolerance_days_per_decade"]
for species, result in trends["species"].items():
    sites, paired, agrees = expected_counts[species]
    rows = result["long_sites"]
    lower, upper = result["long_interval"]
    assert len(rows) == sites and len(result["paired_sites"]) == paired
    assert isclose(median(row["first"] - row["peak"] for row in rows), result["long_median_lag"])
    assert result["within_working_tolerance"] == agrees == (-margin < lower < upper < margin)

expected_visits = {"Orange-tip": (340, 38, 112, 19), "Green Hairstreak": (111, 22, 14, 2),
                   "Dingy Skipper": (117, 14, 0, 0)}
for name, result in effort["outcomes"].items():
    rows = result["site_years"]
    seasons, sites, first_shifts, peak_shifts = expected_visits[name]
    assert len(rows) == seasons and len({row["site"] for row in rows}) == sites
    for i, expected in enumerate((first_shifts, peak_shifts)):
        changes = [row["early_shift"][i] for row in rows]
        assert sum(x > 0 for x in changes) == expected
        assert all(x >= 0 for x in changes)
        assert isclose(mean(changes), result["mean_early_shift_days"][i])
        assert isclose(mean(row["random_mean_shift"][i] for row in rows), result["mean_random_shift_days"][i])
print("VERIFIED: artifact hashes, three paired trends, and 568 visit-removal site-years")
