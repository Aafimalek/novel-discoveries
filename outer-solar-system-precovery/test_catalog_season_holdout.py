"""Measure how archival candidates change forecasts for the 2025 catalog season."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from math import hypot, sqrt
from pathlib import Path
from statistics import mean, median

from astropy.utils import iers
from fit_pz4_orbit import Dynamics, fit, forecast, read_json


def run(a):
    iers.conf.auto_download = False
    older = read_json(a.catalog)[0]["ADES_DF"]
    newest = read_json(a.catalog_refresh)[0]["ADES_DF"]
    if older != newest:
        raise ValueError("The live observation rows differ from the pinned release")
    catalog = sorted(newest, key=lambda row: row["obstime"])
    training = [row for row in catalog if row["obstime"][:4] in ("2023", "2024")]
    test = [row for row in catalog if row["obstime"].startswith("2025")]
    if len(training) != 8 or len(test) != 13:
        raise ValueError("Unexpected held-out catalog observations")
    old = read_json(a.earlier)
    sep = read_json(a.september)
    settings = {"catalog_2023_2024": [], "with_2022": [sep], "with_2019": old, "with_all_candidates": [*old, sep]}
    model = Dynamics(a.orbit_inputs, training, [*old, sep, *test], False)
    state_guess = model.seed(training, 40)
    reports = {}
    for label, addition in settings.items():
        result, state, cov = fit(model, [*training, *addition], state_guess, .15, .05)
        rows = forecast(model, test, state, cov)
        errors = [hypot(*row["observed_minus_predicted_arcsec_xy"]) for row in rows]
        reports[label] = {"fit": result, "forecast": rows, "median_arcsec": median(errors),
                          "rms_arcsec": sqrt(mean(e*e for e in errors))}
        print(label, reports[label]["rms_arcsec"], reports[label]["median_arcsec"], flush=True)
    out = {"catalog_count": len(catalog), "training_count": len(training), "holdout_count": len(test),
           "holdout_nights": dict(Counter(row["obstime"][:10] for row in test)), "fits": reports,
           "sha256": {name: sha256(getattr(a, name).read_bytes()).hexdigest()
                      for name in ("catalog", "catalog_refresh", "earlier", "september")}}
    a.output.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n", encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("orbit_inputs", "catalog", "catalog_refresh", "earlier", "september", "output"):
        parser.add_argument(field, type=Path)
    run(parser.parse_args())
