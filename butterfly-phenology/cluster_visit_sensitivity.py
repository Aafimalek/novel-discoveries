"""Estimate visit-removal uncertainty by resampling whole monitoring sites."""
import argparse
from collections import defaultdict
import json
from pathlib import Path

import numpy as np

SEED = 20261202
DRAWS = 10000


def cluster_rows(rows):
    groups = defaultdict(list)
    for row in rows:
        groups[row["site"]].append(row["early_shift"])
    values = [np.asarray(groups[site], dtype=float) for site in sorted(groups)]
    contrasts = [obs[:, 0] - obs[:, 1] for obs in values]
    date_counts = np.array([len(obs) for obs in values])
    sums = np.array([obs.sum() for obs in contrasts])
    choices = np.random.default_rng(SEED).integers(len(values), size=(DRAWS, len(values)))
    rates = sums[choices].sum(axis=1) / date_counts[choices].sum(axis=1)
    return {"site_count": len(date_counts), "site_year_count": int(date_counts.sum()),
            "mean_first_minus_peak_shift_days": float(sums.sum() / date_counts.sum()),
            "site_bootstrap_95_interval_days": np.quantile(rates, [.025, .975]).tolist()}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("effort", type=Path)
    p.add_argument("output", type=Path)
    a = p.parse_args()
    outcomes = json.loads(a.effort.read_bytes())["outcomes"]
    result = {species: cluster_rows(value["site_years"]) for species, value in outcomes.items()}
    a.output.write_text(json.dumps({"seed": SEED, "draws": DRAWS, "species": result},
                                    sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(result)
