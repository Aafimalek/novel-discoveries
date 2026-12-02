"""Evaluate the published light-time and quadratic ephemerides without refitting."""
import argparse
import json
from math import sqrt
from pathlib import Path
from statistics import mean, median

from fit_limb_darkened import CONTROL, SECONDS, TEST

PERIOD_DAYS = 1.33823139
REFERENCE_BTJD = -819.441282
VELOCITY = (-17.4, -1.03, .180)
LIGHT_M_PER_S = 299792458
JULIAN_YEAR_DAYS = 365.25


def delay_seconds(btjd):
    years = btjd / JULIAN_YEAR_DAYS
    distance_julian_year = sum(b * years**(i + 2) / (i + 2) for i, b in enumerate(VELOCITY))
    return distance_julian_year * JULIAN_YEAR_DAYS * SECONDS / LIGHT_M_PER_S


def light_time_prediction(btjd):
    orbit = round((btjd - REFERENCE_BTJD) / PERIOD_DAYS)
    linear = REFERENCE_BTJD + orbit * PERIOD_DAYS
    return linear + (delay_seconds(linear) - delay_seconds(REFERENCE_BTJD)) / SECONDS


def decay_prediction(btjd):
    reference = 2456505.749138 - 2457000
    period = 1.338231380
    orbit = round((btjd - reference) / period)
    return reference + period * orbit - .98e-10 * orbit**2


MODELS = {
    "light_time": (light_time_prediction, "https://doi.org/10.3847/PSJ/ae21db",
                   "equations 10 and 14, rounded Table 1"),
    "decay": (decay_prediction, "https://doi.org/10.1093/mnras/staf1009", "equation 3"),
}


def residual(btjd, ephemeris):
    return (btjd - ephemeris(btjd)) * SECONDS


def summarize(rows):
    values = [row["residual_seconds"] for row in rows]
    return {"count": len(values), "rms_seconds": sqrt(mean(x*x for x in values)),
            "mean_seconds": mean(values), "median_seconds": median(values)}


def run(timings_path, output):
    timings = json.loads(timings_path.read_bytes())["times"]
    result = {}
    for name, (ephemeris, source, version) in MODELS.items():
        control = [{"residual_seconds": residual(bjd - 2457000, ephemeris)} for bjd in CONTROL]
        model = {"source": source, "version": version, "published_sector_96": summarize(control), "heldout": {}}
        for cadence in (120, 20):
            rows = [dict(sector=x["sector"], epoch=x["epoch"], residual_seconds=residual(x["btjd"], ephemeris))
                    for x in timings if x["sector"] in TEST and x["cadence"] == cadence]
            model["heldout"][str(cadence)] = {"all": summarize(rows),
                                             "by_sector": {str(s): summarize([x for x in rows if x["sector"] == s])
                                                           for s in sorted(TEST)}, "rows": rows}
        result[name] = model
        print(name, model["published_sector_96"])
        for cadence, entry in model["heldout"].items():
            print(cadence, entry["all"], entry["by_sector"])
    output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("timings", type=Path)
    cli.add_argument("output", type=Path)
    args = cli.parse_args()
    run(args.timings, args.output)
