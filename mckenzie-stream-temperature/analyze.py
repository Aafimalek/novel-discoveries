"""Evaluate a published river-temperature transfer on later approved USGS data."""
import argparse
from collections import Counter
from datetime import date, timedelta
from hashlib import sha256
import json
from math import isfinite
from pathlib import Path
from statistics import linear_regression, mean

SITES = ("14162500", "14163150")
TRAIN = range(2017, 2021)
TEST = range(2021, 2026)
SOURCE_URL = (
    "https://waterservices.usgs.gov/nwis/dv/?format=rdb&sites=14162500,14163150"
    "&parameterCd=00010&statCd=00003&startDT=2017-01-01&endDT=2025-12-31&siteStatus=all"
)


def read_approved(path):
    readings = {site: {} for site in SITES}
    seen = set()
    flags = Counter()
    for line in path.read_text(encoding="ascii").splitlines():
        fields = line.split("\t")
        if fields[0] == "agency_cd":
            value_header = next(key for key in fields if key.endswith("_00010_00003"))
            value_index = fields.index(value_header)
            flag_index = fields.index(value_header+"_cd")
        if fields[0] != "USGS":
            continue
        site, day = fields[1], date.fromisoformat(fields[2])
        if (site, day) in seen or site not in readings:
            raise ValueError(f"Unexpected repeated site-day {site} {day}")
        seen.add((site, day))
        value, flag = fields[value_index], fields[flag_index]
        flags[f"{site}:{flag}"] += 1
        if flag == "A" and value and isfinite(float(value)):
            readings[site][day] = float(value)
    return readings, flags


def paired(readings, years, months):
    upstream, downstream = (readings[site] for site in SITES)
    return [(day, upstream[day], downstream[day]) for day in sorted(upstream.keys() & downstream.keys())
            if day.year in years and day.month in months]


def score(rows, slope, offset):
    predicted = [slope*x+offset for _, x, _ in rows]
    differences = [guess-y for guess, (_, _, y) in zip(predicted, rows)]
    result = {
        "n": len(rows), "bias_c": mean(differences), "mae_c": mean(map(abs, differences)),
        "thresholds": {},
    }
    for limit in (16, 18, 20):
        pairs = Counter((y >= limit, guess >= limit) for guess, (_, _, y) in zip(predicted, rows))
        result["thresholds"][str(limit)] = {
            "true_positive": pairs[True, True], "true_negative": pairs[False, False],
            "false_positive": pairs[False, True], "false_negative": pairs[True, False],
        }
    return result


def analyze(path):
    readings, flags = read_approved(path)
    all_months = range(1, 13)
    summer = range(6, 10)
    fit = linear_regression(*zip(*[(x, y) for _, x, y in paired(readings, TRAIN, all_months)]))
    models = {"published": (1.14, -.75), "refit_through_2020": (fit.slope, fit.intercept), "vida": (1., 0.)}
    test = paired(readings, TEST, summer)
    test_peak = paired(readings, TEST, (7, 8))
    coverage = {}
    for year in (*TRAIN, *TEST):
        start = date(year, 6, 1)
        calendar = [start+timedelta(days=d) for d in range(122)]
        coverage[str(year)] = {site: sum(day in readings[site] for day in calendar) for site in SITES}
        coverage[str(year)]["paired"] = len(paired(readings, [year], summer))
    return {
        "archive": SOURCE_URL, "archive_sha256": sha256(path.read_bytes()).hexdigest(),
        "approval_counts": dict(flags), "summer_coverage": coverage,
        "training_days": len(paired(readings, TRAIN, all_months)),
        "models": {
            name: {
                "slope": slope, "offset_c": offset,
                "summer_2017_2020": score(paired(readings, TRAIN, summer), slope, offset),
                "summer_2021_2025": score(test, slope, offset),
                "july_august_2021_2025": score(test_peak, slope, offset),
                "by_test_year": {str(y): score([row for row in test if row[0].year == y], slope, offset)
                                 for y in TEST},
             } for name, (slope, offset) in models.items()
        },
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rdb", type=Path)
    parser.add_argument("result", type=Path)
    args = parser.parse_args()
    args.result.write_text(json.dumps(analyze(args.rdb), indent=2, sort_keys=True)+"\n",
                           encoding="utf-8", newline="\n")
