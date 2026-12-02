"""Compare the 2026 timings with the two phase readings of Harre et al.'s printed light-time law."""
import argparse
import json
from math import atan2, cos, pi, sin, sqrt
from pathlib import Path

import numpy as np

P_INNER = 1.338231350
T_INNER = 6505.74864 - 7000
P_OUTER = 10600.
TC_OUTER = 8260. - 7000
K_OUTER = 93.
ECC = 0.040
OMEGA = 2.50
C_M_PER_S = 299792458.
SECONDS_PER_DAY = 86400.
HISTORICAL = {2, 28, 29, 69, 96}
HOLDOUT = {103, 105, 106}


def mean_at_conjunction():
    true = pi/2 - OMEGA
    ecc = 2*atan2(sqrt(1-ECC)*sin(true/2), sqrt(1+ECC)*cos(true/2))
    return ecc - ECC*sin(ecc)


def delay(btjd, phase):
    mean = 2*pi*(btjd - TC_OUTER)/P_OUTER + phase
    ecc = mean.copy()
    for _ in range(8):
        ecc -= (ecc-ECC*np.sin(ecc)-mean) / (1-ECC*np.cos(ecc))
    if not np.allclose(ecc - ECC*np.sin(ecc), mean, rtol=0, atol=1e-12):
        raise ValueError("Kepler solver failed")
    # Equivalent to the Irwin delay in eccentric anomaly. K gives a_star*sin(i).
    projected_axis_m = K_OUTER * (P_OUTER*SECONDS_PER_DAY) * sqrt(1-ECC**2) / (2*pi)
    return projected_axis_m/C_M_PER_S * (
        np.cos(ecc)*sin(OMEGA) + sqrt(1-ECC**2)*np.sin(ecc)*cos(OMEGA))


def compare(rows, cadence, phase):
    train = [r for r in rows if r["cadence"] == 120 and r["sector"] in HISTORICAL]
    test = [r for r in rows if r["cadence"] == cadence and r["sector"] in HOLDOUT]
    if len(train) != 78 or len(test) != {120: 42, 20: 43}[cadence]:
        raise ValueError("Unexpected training or evaluation set")
    y = np.array([r["btjd"] for r in train + test])
    orbit = np.rint((y - T_INNER)/P_INNER)
    linear = T_INNER + orbit*P_INNER
    observed_oc = (y-linear)*SECONDS_PER_DAY
    nt = len(train)
    x = (orbit-orbit[:nt].mean())/1000
    sd = np.array([max(25, r["formal_seconds"]) for r in train])
    trend = delay(linear, phase)
    out = {}
    for degree in (1, 2):
        design = np.vander(x, degree+1)
        beta = np.linalg.lstsq(design[:nt]/sd[:, None], (observed_oc-trend)[:nt]/sd, rcond=None)[0]
        residual = observed_oc - trend - design@beta
        out["offset_period" if degree == 1 else "offset_period_curvature"] = {
            "training_chi2": float(np.sum((residual[:nt]/sd)**2)),
            "test_rms_seconds": float(np.sqrt(np.mean(residual[nt:]**2))),
            "test_residual_seconds": residual[nt:].tolist(),
        }
    return out


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("timings", type=Path)
    p.add_argument("output", type=Path)
    a = p.parse_args()
    rows = json.loads(a.timings.read_bytes())["times"]
    result = {"source": "https://arxiv.org/html/2611.16782v1", "phase_readings": {}}
    for label, phase in (("printed_eq3", 0.), ("edge_on_conjunction", mean_at_conjunction())):
        result["phase_readings"][label] = {str(c): compare(rows, c, phase) for c in (120, 20)}
        for c, stats in result["phase_readings"][label].items():
            print(label, c, {model: (metrics["training_chi2"], metrics["test_rms_seconds"])
                             for model, metrics in stats.items()})
    a.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
