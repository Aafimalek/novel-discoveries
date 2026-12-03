"""Check the matched trends using robust slopes and coarser spatial blocks."""
import argparse
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
from statistics import median
from zipfile import ZipFile

import numpy as np
import pandas as pd

SEED = 20261202
DRAWS = 10000
LETTERS = "ABCDEFGHJKLMNOPQRSTUVWXYZ"


def grid_coordinates(label):
    first, second = (LETTERS.index(char) for char in label)
    east = ((first - 2) % 5) * 5 + second % 5
    north = (19 - first // 5 * 5) - second // 5
    return east, north


def trend_difference(frame):
    years = frame["YEAR"].to_numpy(dtype=float)
    first, peak = frame[["FIRSTDAY", "PEAKDAY"]].to_numpy(dtype=float).T
    i, j = np.triu_indices(len(years), k=1)
    gap = years[j] - years[i]
    if np.any(gap <= 0):
        raise ValueError("Repeated or unsorted phenology years")
    return float(10 * (np.median((first[j]-first[i])/gap) - np.median((peak[j]-peak[i])/gap)))


def clustered_interval(rows, key, block_size):
    groups = defaultdict(list)
    for row in rows:
        e, n = grid_coordinates(row["grid"])
        groups[e//block_size, n//block_size].append(row[key])
    blocks = [np.asarray(groups[xy]) for xy in sorted(groups)]
    if len(blocks) < 4:
        raise ValueError("Fewer than four spatial blocks")
    rng = np.random.default_rng(SEED)
    indices = rng.integers(len(blocks), size=(DRAWS, len(blocks)))
    draws = [np.median(np.concatenate([blocks[i] for i in sample])) for sample in indices]
    low, high = np.quantile(draws, [.025, .975])
    return {"blocks": len(blocks), "median": median(row[key] for row in rows),
            "interval": [float(low), float(high)], "within_one_day_per_decade": bool(-1 < low < high < 1)}


def run(source, matched, output):
    base = json.loads(matched.read_bytes())
    if sha256(source.read_bytes()).hexdigest() != base["input_sha256"]:
        raise ValueError("Input hash differs from the primary analysis")
    with ZipFile(source) as bundle, bundle.open("data/ukbmsphenology2024.csv") as stream:
        frame = pd.read_csv(stream, encoding="cp1252", low_memory=False)
    frame = frame.loc[frame["SPECIES_NAME"].isin(base["species"])].copy()
    for name in ("YEAR", "FIRSTDAY", "PEAKDAY", "MEAN_FLIGHT_DATE"):
        frame[name] = pd.to_numeric(frame[name], errors="coerce")
    frame = frame.dropna(subset=["SITENO", "GRIDREF", "YEAR", "FIRSTDAY", "PEAKDAY", "MEAN_FLIGHT_DATE"])
    grouped = frame.groupby(["SPECIES_NAME", "SITENO"])
    report = {}
    for species, result in base["species"].items():
        sites = []
        for site in result["long_sites"]:
            rows = grouped.get_group((species, site["site"])).sort_values("YEAR")
            if len(rows) != site["n"]:
                raise ValueError(f"Paired site-year cohort changed for {species}, {site['site']}")
            sites.append({"site": site["site"], "grid": site["grid"], "ols": site["lag"],
                          "theil_sen": trend_difference(rows)})
        fits = {f"{estimator}_{size*100}km": clustered_interval(sites, estimator, size)
                for estimator in ("ols", "theil_sen") for size in (1, 2)}
        report[species] = {"fits": fits, "sites": sites}
        print(species, fits, flush=True)
    out = {"draws": DRAWS, "seed": SEED, "source_sha256": base["input_sha256"], "species": report}
    output.write_text(json.dumps(out, sort_keys=True, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("matched", type=Path)
    p.add_argument("output", type=Path)
    a = p.parse_args()
    run(a.source, a.matched, a.output)
