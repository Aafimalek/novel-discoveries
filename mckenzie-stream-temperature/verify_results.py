"""Independently verify the river-temperature holdout and the second USGS delivery route."""
import argparse
import csv
from decimal import Decimal
from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
D = Decimal
SITES = ("14162500", "14163150")
YEARS = list(range(2017, 2026))


def read_rdb(path, qualifications=("A",)):
    values = {}
    for line in path.read_text(encoding="ascii").splitlines():
        if not line.startswith("USGS\t"):
            continue
        _, site, day, value, qualification = line.split("\t")
        if qualification in qualifications and value:
            key = (site, day)
            assert key not in values
            values[key] = D(value)
    return values


def read_ogc(path):
    archive = json.loads(path.read_bytes())
    values = {}
    for row in archive["features"]:
        p = row["properties"]
        if p["approval_status"] != "Approved" or p["qualifier"] is not None:
            continue
        assert p["parameter_code"] == "00010" and p["statistic_id"] == "00003"
        assert p["unit_of_measure"] == "degC" and p["monitoring_location_id"].startswith("USGS-")
        key = (p["monitoring_location_id"].removeprefix("USGS-"), p["time"])
        assert key not in values
        values[key] = D(p["value"])
    assert not any(row["rel"] == "next" for row in archive["links"])
    return values


def verify(args):
    raw = ROOT/"usgs-daily-means.rdb"
    values = read_rdb(raw)
    expanded = read_rdb(raw, ("A", "A:[4]"))
    if args.ogc is not None:
        ogc = read_ogc(args.ogc)
        assert expanded == ogc, (len(expanded), len(ogc), len(expanded.keys() ^ ogc.keys()))
        print(f"VERIFIED: {len(ogc)} approved site-days agree across the two USGS APIs")
        if args.write_ogc:
            with args.write_ogc.open("w", newline="", encoding="ascii") as out:
                writer = csv.writer(out, lineterminator="\n")
                writer.writerow(["site", "date", "mean_water_temperature_c"])
                writer.writerows((site, day, v) for (site, day), v in sorted(ogc.items()))
    with (ROOT/"usgs-ogc-approved.csv").open(newline="", encoding="ascii") as snapshot:
        frozen = {(r["site"], r["date"]): D(r["mean_water_temperature_c"]) for r in csv.DictReader(snapshot)}
    assert expanded == frozen and len(expanded) == 6305 and len(values) == 6290
    omitted = expanded.keys()-values.keys()
    assert len(omitted) == 15
    assert all(day[:4] < "2021" or not "06" <= day[5:7] <= "09" for _, day in omitted)
    target = ROOT/"results.json"
    saved = json.loads(target.read_bytes())
    for line in (ROOT/"SHA256SUMS.txt").read_text(encoding="ascii").splitlines():
        digest, name = line.split("  ", 1)
        assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    assert saved["archive_sha256"] == sha256(raw.read_bytes()).hexdigest()
    pairs = [(day, values[SITES[0], day], y) for (site, day), y in sorted(values.items())
             if site == SITES[1] and (SITES[0], day) in values]
    train = [(x, y) for d, x, y in pairs if d[:4] < "2021"]
    n = len(train)
    sx = sum(x for x, _ in train)
    sy = sum(y for _, y in train)
    slope = (n*sum(x*y for x, y in train)-sx*sy)/(n*sum(x*x for x, _ in train)-sx*sx)
    offset = (sy-slope*sx)/n
    assert saved["training_days"] == n
    summer = [(d, x, y) for d, x, y in pairs if "06" <= d[5:7] <= "09"]
    for year in YEARS:
        assert saved["summer_coverage"][str(year)]["paired"] == sum(d[:4] == str(year) for d, _, _ in summer)
    test = [(d, x, y) for d, x, y in summer if d[:4] >= "2021"]
    assert len(test) == 609
    for name, (m, b) in {"published": (D("1.14"), D("-.75")), "refit_through_2020": (slope, offset),
                         "vida": (D(1), D(0))}.items():
        result = saved["models"][name]
        assert abs(D(str(result["slope"]))-m) < D("1e-12")
        assert abs(D(str(result["offset_c"]))-b) < D("1e-12")
        periods = [(result["summer_2021_2025"], test),
                   (result["summer_2017_2020"], [r for r in summer if r[0][:4] < "2021"]),
                   (result["july_august_2021_2025"], [r for r in test if "07" <= r[0][5:7] <= "08"])]
        periods.extend((result["by_test_year"][str(y)], [r for r in test if r[0][:4] == str(y)])
                       for y in range(2021, 2026))
        for block, rows in periods:
            measurements = [(y, m*x+b) for _, x, y in rows]
            assert block["n"] == len(rows)
            assert abs(D(str(block["bias_c"]))-sum(p-y for y, p in measurements)/len(rows)) < D("1e-12")
            assert abs(D(str(block["mae_c"]))-sum(abs(p-y) for y, p in measurements)/len(rows)) < D("1e-12")
            for threshold, count in block["thresholds"].items():
                t = D(threshold)
                assert count["true_positive"] == sum(y >= t and p >= t for y, p in measurements)
                assert count["true_negative"] == sum(y < t and p < t for y, p in measurements)
                assert count["false_positive"] == sum(y < t <= p for y, p in measurements)
                assert count["false_negative"] == sum(p < t <= y for y, p in measurements)
    if args.replay is not None:
        assert args.replay.read_bytes().replace(b"\r\n", b"\n") == target.read_bytes()
    print("VERIFIED: two USGS API snapshots, 609 held-out summer days, three model scores, and threshold counts")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ogc", type=Path)
    parser.add_argument("--write-ogc", type=Path)
    parser.add_argument("--replay", type=Path)
    verify(parser.parse_args())
