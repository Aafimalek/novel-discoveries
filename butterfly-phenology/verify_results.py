"""Check artifact hashes and recompute reported summaries from the saved site rows."""
from hashlib import sha256
import json
from statistics import median
from math import isclose
from pathlib import Path
from statistics import mean, median

ROOT = Path(__file__).resolve().parent
for line in (ROOT / "SHA256SUMS.txt").read_text().splitlines():
    expected, name = line.split("  ", 1)
    assert sha256((ROOT / name).read_bytes()).hexdigest() == expected, name

trends = json.loads((ROOT / "matched-phenology-results.json").read_bytes())
effort = json.loads((ROOT / "visit-removal-results.json").read_bytes())
cluster = json.loads((ROOT / "effort-cluster-results.json").read_bytes())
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
    clustered = cluster["species"][name]
    assert clustered["site_count"] == sites and clustered["site_year_count"] == seasons
    assert isclose(mean(a-b for a, b in (r["early_shift"] for r in rows)),
                   clustered["mean_first_minus_peak_shift_days"])
    lo, hi = clustered["site_bootstrap_95_interval_days"]
    assert 0 < lo < hi if first_shifts else lo == hi == 0.
print("VERIFIED: artifact hashes, three paired trends, and 568 visit-removal site-years")

sensitivity = json.loads((ROOT / "trend-sensitivity-results.json").read_bytes())
assert sensitivity["source_sha256"] == trends["input_sha256"]
for species, values in sensitivity["species"].items():
    sites = values["sites"]
    saved = trends["species"][species]["long_sites"]
    assert [(r["site"], r["ols"]) for r in sites] == [(r["site"], r["lag"]) for r in saved]
    for label, fit in values["fits"].items():
        estimator = label.rsplit("_", 1)[0]
        assert isclose(median(r[estimator] for r in sites), fit["median"])
        lo, hi = fit["interval"]
        expected = species == "Anthocharis cardamines" or (species == "Callophrys rubi" and estimator == "theil_sen")
        assert fit["within_one_day_per_decade"] == expected == (-1 < lo < hi < 1)
print("VERIFIED: matched sites and trend sensitivity in each species")


window = json.loads((ROOT / "calendar-window-results.json").read_bytes())
assert window["years"] == [1990, 2024]
assert window["draws"] == 10000 and window["seed"] == 20261202

for name, expected in (("Anthocharis cardamines", (113, 79)), ("Callophrys rubi", (29, 18)), ("Erynnis tages", (38, 29))):
    result = window["species"][name]
    assert len({row["site"] for row in result["sites"]}) == expected[0]
    for row in result["sites"]:
        assert 1990 <= row["first_year"] <= 1994 and 2020 <= row["last_year"] <= 2024
    for minimum, count in zip((25, 30), expected):
        chosen = [row for row in result["sites"] if row["n"] >= minimum]
        fit = result["fits"][str(minimum)]
        assert len(chosen) == fit["sites"] == count
        for key, record in fit["intervals"].items():
            assert median(row[key.rsplit("_", 1)[0]] for row in chosen) == record["median"]
            lo, hi = record["interval"]
            assert record["within_one_day_per_decade"] == (-1 < lo < hi < 1)
        passing = {key for key, record in fit["intervals"].items() if record["within_one_day_per_decade"]}
        if name == "Anthocharis cardamines":
            assert sum("_window_" in key for key in passing) == 2
            assert {"ols_full_100km", "ols_full_200km"} <= passing
        else:
            assert not any("_window_" in key for key in passing)
print("VERIFIED: fixed-window site cohorts and the sensitivity of the one-day margin")
