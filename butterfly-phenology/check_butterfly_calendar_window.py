"""Test paired first and peak trends on a common calendar window with strong coverage."""
import argparse
from hashlib import file_digest
import json
from pathlib import Path
from zipfile import ZipFile

import pandas as pd

from check_trend_sensitivity import DRAWS, SEED, clustered_interval, trend_difference
from matched_phenology import slopes


START = 1990
END = 2024
MINIMUM_YEARS = (25, 30)


def run(source, matched, output):
    base = json.loads(matched.read_bytes())
    with source.open("rb") as stream:
        digest = file_digest(stream, "sha256").hexdigest()
    if digest != base["input_sha256"]:
        raise ValueError("Wrong UKBMS phenology release")
    with ZipFile(source) as archive, archive.open("data/ukbmsphenology2024.csv") as stream:
        frame = pd.read_csv(stream, encoding="cp1252", low_memory=False)
    frame = frame.loc[frame["SPECIES_NAME"].isin(base["species"])].copy()
    for name in ("YEAR", "FIRSTDAY", "PEAKDAY", "MEAN_FLIGHT_DATE"):
        frame[name] = pd.to_numeric(frame[name], errors="coerce")
    frame = frame.dropna(subset=["SITENO", "GRIDREF", "YEAR", "FIRSTDAY", "PEAKDAY", "MEAN_FLIGHT_DATE"])
    grouped = frame.groupby(["SPECIES_NAME", "SITENO"])
    result = {}
    for species, record in base["species"].items():
        sites = []
        for site in record["long_sites"]:
            rows = grouped.get_group((species, site["site"])).sort_values("YEAR")
            window = rows.loc[rows["YEAR"].between(START, END)]
            if len(window) < min(MINIMUM_YEARS) or window["YEAR"].min() > START + 4 or window["YEAR"].max() < END - 4:
                continue
            first, peak = slopes(window)
            sites.append({"site": site["site"], "grid": site["grid"], "n": len(window),
                          "first_year": int(window["YEAR"].min()), "last_year": int(window["YEAR"].max()),
                          "ols_window": first - peak, "ols_full": site["lag"],
                          "theil_sen_window": trend_difference(window)})
        fits = {}
        for minimum in MINIMUM_YEARS:
            subset = [site for site in sites if site["n"] >= minimum]
            fits[str(minimum)] = {"sites": len(subset), "intervals": {
                f"{key}_{block * 100}km": clustered_interval(subset, key, block)
                for key in ("ols_window", "ols_full", "theil_sen_window") for block in (1, 2)}}
        result[species] = {"sites": sites, "fits": fits}
        print(species, fits)
    report = {"source_sha256": digest, "years": [START, END], "seed": SEED, "draws": DRAWS, "species": result}
    output.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n", encoding="utf-8", newline="\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("source", "matched", "output"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    run(args.source, args.matched, args.output)
