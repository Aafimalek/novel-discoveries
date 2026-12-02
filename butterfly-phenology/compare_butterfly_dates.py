"""Estimate paired trends in first and peak dates at stable UKBMS sites."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from zipfile import ZipFile

import numpy as np
import pandas as pd

SPECIES = ("Anthocharis cardamines", "Callophrys rubi", "Erynnis tages")
METRICS = ["FIRSTDAY", "PEAKDAY", "MEAN_FLIGHT_DATE"]


def site_trends(rows, minimum, span):
    sites = []
    for number, site in rows.groupby("SITENO"):
        years = site["YEAR"].to_numpy()
        if len(years) < minimum or years.max() - years.min() < span:
            continue
        centered = years - years.mean()
        slopes = 10 * (centered @ site[METRICS].to_numpy()) / (centered @ centered)
        grid = site["GRIDREF"].str[:2].mode()
        if len(grid) != 1 or len(grid.iloc[0]) != 2:
            continue
        sites.append((str(number), str(grid.iloc[0]), len(years), slopes))
    return sites


def summarize(rows, minimum=20, span=25):
    sites = site_trends(rows, minimum, span)
    if not sites:
        return {"sites": 0}
    values = np.stack([site[3] for site in sites])
    paired = values[:, 0] - values[:, 1]
    blocks = [paired[[site[1] == block for site in sites]]
              for block in sorted({site[1] for site in sites})]
    rng = np.random.default_rng(20261202)
    block_samples = []
    if len(blocks) >= 4:
        for inds in rng.integers(len(blocks), size=(2000, len(blocks))):
            block_samples.append(np.median(np.concatenate([blocks[i] for i in inds])))
    return {
        "sites": len(sites), "site_years": sum(site[2] for site in sites), "grid_blocks": len(blocks),
        "median_site_slopes_days_per_decade": dict(zip(METRICS, np.median(values, axis=0).tolist())),
        "median_paired_first_minus_peak_days_per_decade": float(np.median(paired)),
        "paired_difference_block_bootstrap_95_interval": np.quantile(block_samples, [.025,.975]).tolist()
        if block_samples else None,
        "used_site_counts_by_grid": {block: sum(site[1] == block for site in sites)
                                     for block in sorted({site[1] for site in sites})},
    }


def run(path, output):
    with ZipFile(path) as archive:
        with archive.open("data/ukbmsphenology2024.csv") as stream:
            data = pd.read_csv(stream, encoding="cp1252", low_memory=False)
    sampled = data.loc[data["SPECIES_NAME"].isin(SPECIES)].copy()
    for key in ["YEAR", "PEAKCOUNT", *METRICS]:
        sampled[key] = pd.to_numeric(sampled[key], errors="coerce")
    sampled.dropna(subset=["SITENO", "GRIDREF", "YEAR", *METRICS], inplace=True)
    if sampled.duplicated(["SITENO", "SPECIES_NAME", "YEAR"]).any():
        raise ValueError("Expected one record per site, species and year")
    if not (sampled["FIRSTDAY"] <= sampled["PEAKDAY"]).all():
        raise ValueError("Found peak dates preceding first record")
    results = {}
    for name, subset in sampled.groupby("SPECIES_NAME"):
        results[name] = {
            "rows_with_paired_dates": len(subset),
            "fraction_first_date_in_april_1_to_7": float(subset["FIRSTDAY"].between(1, 7).mean()),
            "primary": summarize(subset),
            "peak_at_least_3": summarize(subset[subset["PEAKCOUNT"] >= 3]),
            "exclude_first_week": summarize(subset[subset["FIRSTDAY"] > 7]),
            "1995_onward": summarize(subset[subset["YEAR"] >= 1995], minimum=16, span=20),
        }
        print(name, results[name]["primary"], flush=True)
    result = {"input_sha256": sha256(path.read_bytes()).hexdigest(),
              "source": "https://doi.org/10.5285/b9d237fc-5a79-4449-bcee-34c52d87608f",
              "primary_minimum_years": 20, "primary_year_span": 25, "results": results}
    output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("archive", type=Path)
    cli.add_argument("output", type=Path)
    a = cli.parse_args()
    run(a.archive, a.output)
