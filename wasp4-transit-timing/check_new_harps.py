"""Extract the newly published HARPS visits and test their same-instrument drift."""
import argparse
from collections import defaultdict
from hashlib import sha256
from html.parser import HTMLParser
import json
from math import pi, sin, sqrt
from pathlib import Path
from statistics import mean

SOURCE = "https://arxiv.org/html/2611.16782v1"
SOURCE_SHA256 = "6e912f26bdf3421f84f6a141f8ee3085ff79eae07d7dd1adfc942705ee84da4d"
T0_BTJD = -819.441282
PERIOD_D = 1.33823139
BETAS = (-17.4, -1.03, .180)
DAY_PER_YEAR = 365.25


class TableRows(HTMLParser):
    def __init__(self):
        super().__init__()
        self.rows = []
        self.cells = None
        self.cell = None

    def handle_starttag(self, tag, attrs):
        if tag == "tr":
            self.cells = []
        elif tag == "td" and self.cells is not None:
            self.cell = []

    def handle_data(self, data):
        if self.cell is not None:
            self.cell.append(data)

    def handle_endtag(self, tag):
        if tag == "td" and self.cell is not None:
            self.cells.append("".join(self.cell).strip())
            self.cell = None
        elif tag == "tr" and self.cells is not None:
            if len(self.cells) == 6 and self.cells[-1] == "New observation":
                self.rows.append(self.cells)
            self.cells = None


def extract(path):
    data = path.read_bytes()
    if sha256(data).hexdigest() != SOURCE_SHA256:
        raise ValueError("Unexpected arXiv version or HTML bytes")
    parser = TableRows()
    parser.feed(data.decode("utf-8"))
    rows = [{"bjd_tdb": float("".join(t.split())), "rv_m_s": float("".join(rv.split())),
             "error_m_s": float(err)}
            for t, rv, err, _, _, _ in parser.rows]
    if len(rows) != 15 or any(r["error_m_s"] <= 0 for r in rows):
        raise ValueError("Expected 15 positive-uncertainty newly published observations")
    return rows


def weighted_mean(values, weights):
    return sum(x * w for x, w in zip(values, weights)) / sum(weights)


def night_means(rows, amplitude):
    groups = defaultdict(list)
    for row in rows:
        groups[round(row["bjd_tdb"])].append(row)
    result = []
    for date, visits in sorted(groups.items()):
        times = [r["bjd_tdb"] - 2457000 for r in visits]
        apparent = [r["rv_m_s"] + amplitude * sin(2*pi*(t-T0_BTJD)/PERIOD_D)
                    for r, t in zip(visits, times)]
        weights = [r["error_m_s"]**-2 for r in visits]
        result.append({"rounded_bjd_tdb": date, "exposures": len(visits),
                       "mean_btjd": weighted_mean(times, weights),
                       "systemic_rv_m_s": weighted_mean(apparent, weights),
                       "internal_error_m_s": sqrt(1 / sum(weights))})
    return result


def light_time_velocity(year):
    return sum(beta * year**power for power, beta in enumerate(BETAS, 1))


def comparison(nights, night_floor):
    x = [n["mean_btjd"] / DAY_PER_YEAR for n in nights]
    y = [n["systemic_rv_m_s"] for n in nights]
    w = [1/(n["internal_error_m_s"]**2 + night_floor**2) for n in nights]
    xbar, ybar = weighted_mean(x, w), weighted_mean(y, w)
    leverage = sum(wi * (xi-xbar)**2 for xi, wi in zip(x, w))
    slope = sum(wi * (xi-xbar)*(yi-ybar) for wi, xi, yi in zip(w, x, y)) / leverage
    expected = [light_time_velocity(year) for year in x]
    difference = [yi-ui for yi, ui in zip(y, expected)]
    offset = weighted_mean(difference, w)
    return {"night_floor_m_s": night_floor, "drift_m_s_per_year": slope,
            "conditional_drift_error_m_s_per_year": sqrt(1 / leverage),
            "flat_chi2": sum(wi * (yi-ybar)**2 for wi, yi in zip(w, y)),
            "light_time_chi2": sum(wi * (di-offset)**2 for wi, di in zip(w, difference)),
            "predicted_first_to_last_change_m_s": expected[-1]-expected[0],
            "observed_first_to_last_change_m_s": y[-1]-y[0]}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("html", type=Path)
    cli.add_argument("output", type=Path)
    args = cli.parse_args()
    rows = extract(args.html)
    nights = night_means(rows, 237.6)
    if [n["exposures"] for n in nights] != [3, 3, 3, 6]:
        raise ValueError("Unexpected distribution across observing nights")
    result = {"source": SOURCE, "source_sha256": SOURCE_SHA256, "measurements": rows,
              "night_means": nights,
              "comparisons": [comparison(nights, jitter) for jitter in (0, 8, 14, 20)],
              "amplitude_sensitivity": {
                  str(k): comparison(night_means(rows, k), 14) for k in (232.4, 242.8)}}
    args.output.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    for n in nights:
        print(n)
    for fit in result["comparisons"]:
        print(fit)
