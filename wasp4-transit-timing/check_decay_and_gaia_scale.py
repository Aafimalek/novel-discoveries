"""Quantify conditional transit curvature and the expected Gaia-scale stellar motion."""
import argparse
import csv
from datetime import date
from hashlib import sha256
import json
from math import cos, pi, sin, sqrt
from pathlib import Path

import numpy as np

from check_joint_timing_shape import (
    ECC, K_OUTER, OMEGA, P_INNER, P_OUTER, SECONDS_PER_DAY, TC_OUTER, T_INNER,
    delay, mean_at_conjunction,
)

AU_M = 149597870700.


def timing_fit(rows, phase, omitted=None):
    chosen = [row for row in rows if row["sector"] != omitted]
    time = np.asarray([row["btjd"] for row in chosen])
    epoch = np.rint((time-T_INNER)/P_INNER)
    linear = T_INNER + epoch * P_INNER
    x = (epoch-epoch.mean()) / 1000
    y = (time-linear)*SECONDS_PER_DAY - delay(linear, phase)
    sd = np.asarray([max(25, row["formal_seconds"]) for row in chosen])
    design = np.vander(x, 3)
    weighted = design / sd[:, None]
    beta = np.linalg.lstsq(weighted, y/sd, rcond=None)[0]
    residual = y - design@beta
    chi2 = np.sum((residual/sd)**2)
    variance = np.linalg.inv(weighted.T@weighted)[0, 0]
    scale = 2 * 365.25 * 1000 / (1e6 * P_INNER)
    return {"rows": len(chosen), "drift_ms_per_year": float(beta[0]*scale),
            "formal_error_ms_per_year": float(sqrt(variance)*scale),
            "rms_seconds": float(np.sqrt(np.mean(residual**2))),
            "chi2": float(chi2), "degrees_of_freedom": len(chosen)-3}


def barycentric_time(day):
    return (date.fromisoformat(day)-date(1970, 1, 1)).days + 2440587.5 - 2457000


def astrometry(distance_pc, phase):
    lower_a_au = K_OUTER * P_OUTER * SECONDS_PER_DAY * sqrt(1-ECC**2) / (2*pi*AU_M)
    lower_mas = 1000*lower_a_au/distance_pc
    numbers = np.linspace(barycentric_time("2014-07-25"), barycentric_time("2020-01-20"), 365)
    mean = 2*pi*(numbers-TC_OUTER)/P_OUTER + phase
    eccentric = mean.copy()
    for _ in range(8):
        eccentric -= (eccentric - ECC*np.sin(eccentric) - mean) / (1-ECC*np.cos(eccentric))
    x = np.cos(eccentric) - ECC
    y = sqrt(1-ECC**2)*np.sin(eccentric)
    across = (x*cos(OMEGA) - y*sin(OMEGA))
    radial = (x*sin(OMEGA) + y*cos(OMEGA))
    design = np.column_stack((np.ones(len(numbers)), (numbers-numbers.mean())/365.25))
    examples = {}
    for inclination in (90, 60, 30):
        axis = lower_mas / sin(np.radians(inclination))
        sky = axis * np.column_stack((across, radial*cos(np.radians(inclination))))
        residual = sky - design @ np.linalg.lstsq(design, sky, rcond=None)[0]
        norm = np.linalg.norm(residual, axis=1)
        examples[str(inclination)] = {"semi_major_axis_mas": axis, "detrended_rms_mas": float(np.sqrt(np.mean(norm**2))),
                                     "detrended_max_mas": float(norm.max())}
    return {"minimum_projected_stellar_axis_au": lower_a_au, "minimum_sky_semimajor_axis_mas": lower_mas,
            "uniform_sampling_date_range": ["2014-07-25", "2020-01-20"], "examples_by_inclination_degrees": examples}


def run(a):
    with a.distance.open(encoding="utf-8", newline="") as stream:
        star, = list(csv.DictReader(stream))
    if star["pl_name"] != "WASP-4 b":
        raise ValueError("Unexpected archive source")
    distance = float(star["sy_dist"])
    records = json.loads(a.timings.read_bytes())["times"]
    rows = [row for row in records if row["cadence"] == 120]
    sectors = sorted({row["sector"] for row in rows})
    if len(rows) != 120 or len(sectors) != 8:
        raise ValueError("Expected the eight 120-second cadence sectors")
    report = {"distance_pc": distance,
              "sha256": {k: sha256(getattr(a, k).read_bytes()).hexdigest() for k in ("distance", "timings")},
              "phase_readings": {}}
    for name, phase in (("printed_eq3", 0.), ("edge_on_conjunction", mean_at_conjunction())):
        fits = {str(s): timing_fit(rows, phase, s) for s in sectors}
        report["phase_readings"][name] = {"all_120s": timing_fit(rows, phase), "leave_one_sector_out": fits,
                                           "idealized_astrometry": astrometry(distance, phase)}
        print(name, report["phase_readings"][name]["all_120s"],
              [round(row["drift_ms_per_year"], 2) for row in fits.values()],
              report["phase_readings"][name]["idealized_astrometry"], flush=True)
    a.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("timings", "distance", "output"):
        cli.add_argument(name, type=Path)
    run(cli.parse_args())
