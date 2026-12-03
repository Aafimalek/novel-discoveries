"""Verify and visualize a Gaia-ephemeris test on the independent TESS timing series."""
import argparse

import json
from pathlib import Path

from astropy.time import Time
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import pandas as pd
from scipy.optimize import minimize

ROOT = Path(__file__).resolve().parent
BASE_EPOCH = 1414.848
BASE_PERIOD = 5.490904
DAY_SECONDS = 86400
AU_LIGHT_SECONDS = 499.004783836
PHASE_REFERENCE = 2600
CAMPAIGN_LIMITS = [20, 50, 80]
CAMPAIGN_NAMES = ["2018–19", "2020–21", "2023", "2024–25"]


def tcb_from_btjd(time):
    return Time(2457000, time, format="jd", scale="tdb").tcb.jd - 2457936.875


def model_shape(tcb, period, t_peri, eccentricity, omega):
    mean_anomaly = (2 * np.pi * (tcb - t_peri) / period + np.pi) % (2 * np.pi) - np.pi
    anomaly = np.array(mean_anomaly)
    for _ in range(12):
        anomaly -= ((anomaly - eccentricity * np.sin(anomaly) - mean_anomaly)
                    / (1 - eccentricity * np.cos(anomaly)))
    return ((np.cos(anomaly) - eccentricity) * np.sin(omega)
            + np.sqrt(1 - eccentricity**2) * np.sin(anomaly) * np.cos(omega))


def gaia_shape(tcb, orbit):
    return model_shape(tcb, orbit.period, orbit.t_periastron,
                       orbit.eccentricity, np.deg2rad(orbit.arg_periastron))


def rms(vector):
    return float(np.sqrt(np.mean(vector**2)))


def regress(design, y, training=slice(None)):
    return np.linalg.lstsq(design[training], y[training], rcond=None)[0]


def sector_times(records):
    records = records.copy()
    records["delay"] = DAY_SECONDS * (
        records.midpoint - BASE_EPOCH - BASE_PERIOD * records.cycle)
    return records.groupby("sector", as_index=False)[["cycle", "midpoint", "delay"]].median()


def season_test(records, orbit):
    tcb = tcb_from_btjd(records.midpoint.to_numpy())
    cycle = (records.cycle.to_numpy() - 220) / 200
    y = records.delay.to_numpy()
    constant = np.ones(len(records))
    linear = np.column_stack([constant, cycle])
    quadratic = np.column_stack([linear, cycle**2])
    shape = gaia_shape(tcb, orbit)
    outer = np.column_stack([linear, shape])
    designs = {"linear": linear, "quadratic": quadratic, "gaia": outer}
    fits = {name: regress(matrix, y) for name, matrix in designs.items()}
    campaign = np.digitize(records.sector.to_numpy(), CAMPAIGN_LIMITS)
    held = []
    for index, name in enumerate(CAMPAIGN_NAMES):
        test = campaign == index
        train = ~test
        trained = {key: regress(matrix, y, train) for key, matrix in designs.items()}
        held.append({"campaign": name, "sectors": int(test.sum()),
                     "gaia_scale_seconds": float(trained["gaia"][-1]),
                     **{key: rms(y[test] - matrix[test] @ trained[key])
                        for key, matrix in designs.items()}})
    coefficients = fits["gaia"]
    out = {"sectors": len(records),
           "rms_seconds": {name: rms(y - mat @ fits[name]) for name, mat in designs.items()},
           "gaia_scale_seconds": float(coefficients[-1]),
           "binary_period_days": float(BASE_PERIOD + coefficients[1] / (200 * DAY_SECONDS)),
           "holdouts": held}
    return out, fits


def timing_only_period(records, orbit):
    """Check the preferred timing phase and period with Gaia eccentricity and omega fixed."""
    tcb = tcb_from_btjd(records.midpoint.to_numpy())
    new_ref = float(tcb_from_btjd(PHASE_REFERENCE))
    phase_ref = (new_ref - orbit.t_periastron) / orbit.period
    omega = np.deg2rad(orbit.arg_periastron)
    x = (records.cycle.to_numpy() - 220) / 200
    y = records.delay.to_numpy()

    def profile(parameters):
        period, shift = parameters
        peri = new_ref - (phase_ref - shift) * period
        design = np.column_stack([
            np.ones(len(records)), x, model_shape(tcb, period, peri, orbit.eccentricity, omega)])
        fit = regress(design, y)
        if fit[-1] < 0:
            return rms(y - design[:, :2] @ regress(design[:, :2], y))
        return rms(y - design @ fit)

    seed = min(((p, shift) for p in range(600, 1501, 20) for shift in np.linspace(-0.5, 0.5, 41)),
               key=profile)
    fit = minimize(profile, seed, method="Nelder-Mead",
                   bounds=[(600, 1500), (-0.5, 0.5)], options={"xatol": 1e-9})
    period, shift = fit.x
    return {"period_days": float(period), "periastron_offset_at_reference_cycle": float(shift),
            "equivalent_shift_days": float(shift * period), "rms_seconds": float(fit.fun)}


def compare_replayed_timings(path, baseline):
    key_columns = {"trapezoid-times.csv": ["sector", "kind", "cycle", "flux"],
                   "edge-times.csv": ["sector", "cycle", "flux", "family"]}
    for filename, keys in key_columns.items():
        a = pd.read_csv(path / filename).sort_values(keys).reset_index(drop=True)
        b = pd.read_csv(baseline / filename).sort_values(keys).reset_index(drop=True)
        assert a[keys].equals(b[keys]), filename
        use = np.ones(len(a), dtype=bool)
        if "use" in a.columns:
            assert a.use.equals(b.use), filename
            use = a.use
        difference = np.max(np.abs(a.midpoint[use] - b.midpoint[use])) * DAY_SECONDS
        assert difference < 0.5, (filename, difference)
        print(f"{filename}: archived inputs reproduce all usable midpoints within {difference:.3f} s")
    a = pd.read_csv(path / "gaia-orbit.csv")
    b = pd.read_csv(baseline / "gaia-orbit.csv")
    selected = ["source_id", "solution_type", "period", "t_periastron", "semi_major_axis",
                "parallax", "inclination", "arg_periastron", "eccentricity"]
    pd.testing.assert_frame_equal(a[selected], b[selected])
    if (baseline / "source-positions.json").exists():
        a = json.loads((path / "source-positions.json").read_text())
        b = json.loads((baseline / "source-positions.json").read_text())
        np.testing.assert_allclose(
            [q["distance_from_binary_arcsec"] for q in a],
            [q["distance_from_binary_arcsec"] for q in b], atol=0.05)


def figure(table, alternate, fits, orbit, output, holdouts):
    plt.rcParams.update({"font.size": 10, "axes.spines.right": False, "axes.spines.top": False})
    fig, (ax, bx) = plt.subplots(2, 1, figsize=(8.2, 5.4),
                                 gridspec_kw={"height_ratios": [2.4, 1.0]}, layout="constrained")
    grid = np.linspace(table.midpoint.min() - 30, table.midpoint.max() + 35, 1200)
    lt = fits["gaia"]
    y_fit = lt[-1] * gaia_shape(tcb_from_btjd(grid), orbit)
    ax.plot(grid, y_fit, color="#174878", lw=1.7, label="Gaia orbit scaled to TESS")

    for data, marker, color, label in (
        (table, "o", "#205d87", "Trapezoid with curved baseline"),
        (alternate, "s", "#d77738", "Independent eclipse edges"),
    ):
        linear = lt[0] + lt[1] * (data.cycle - 220) / 200
        ax.scatter(data.midpoint, data.delay - linear, s=18, color=color, marker=marker,
                   alpha=0.82, linewidths=0, label=label)
    ax.axhline(0, lw=0.6, color="0.6")
    ax.legend(loc="lower left", frameon=False, ncols=3, fontsize=8)
    ax.set(xlabel="BJD (TDB) − 2457000", ylabel="Primary eclipse delay (s)")

    x = np.arange(len(holdouts))
    for i, (key, label, color) in enumerate(
        [("linear", "Constant period", "#b2b8bf"), ("quadratic", "Period drift", "#657689"),
         ("gaia", "Gaia orbit", "#215e88")]
    ):
        bx.bar(x + (i - 1) * 0.24, [d[key] for d in holdouts], width=0.23, label=label, color=color)
    bx.set_xticks(x, [d["campaign"] for d in holdouts])
    bx.set(ylabel="Prediction RMS (s)", xlabel="Campaign excluded from timing fit")
    bx.set_ylim(0, 305)
    bx.legend(frameon=False, ncols=3, loc="upper left", fontsize=8)
    fig.savefig(output, dpi=200)
    plt.close(fig)


def analyze(data, output):
    orbit = pd.read_csv(data / "gaia-orbit.csv").iloc[0]
    assert orbit.source_id == 4763215458223067136 and orbit.solution_type == "Orbital"
    table = pd.read_csv(data / "trapezoid-times.csv")
    edge = pd.read_csv(data / "edge-times.csv")
    primary = table[(table.kind == 0) & table.use]
    references = sector_times(primary[primary.flux == "pdc"])
    comparison = {}
    for label, group in primary.groupby("flux"):
        result, _ = season_test(sector_times(group), orbit)
        comparison[label] = {"eclipses": len(group), **result}
    for (label, family), group in edge.groupby(["flux", "family"]):
        result, _ = season_test(sector_times(group), orbit)
        comparison[f"{label}-{family}"] = {"eclipses": len(group), **result}
    result, fits = season_test(references, orbit)
    independent_period = timing_only_period(references, orbit)
    fit_scale = result["gaia_scale_seconds"]
    incline = np.sin(np.deg2rad(orbit.inclination))
    projected_au = abs(fit_scale) / AU_LIGHT_SECONDS
    photocenter_au = orbit.semi_major_axis / orbit.parallax
    f = projected_au**3 / (orbit.period / 365.25)**2
    k = 2 * np.pi * projected_au * 149597870.7 / (orbit.period * DAY_SECONDS
                                                  * np.sqrt(1 - orbit.eccentricity**2))
    positions = json.loads((data / "source-positions.json").read_text())
    assert len(positions) == 4 and all(q["distance_from_binary_arcsec"] < 5 for q in positions)
    assert result["sectors"] == 34 and comparison["pdc"]["eclipses"] == 130
    assert 200 < fit_scale < 204 and 32 < result["rms_seconds"]["gaia"] < 36
    assert [d["gaia"] < d["linear"] for d in result["holdouts"]] == [False, True, True, True]
    for key in ("PDCSAP_FLUX-erf", "PDCSAP_FLUX-ramp", "SAP_FLUX-erf", "SAP_FLUX-ramp"):
        assert (comparison[key]["holdouts"][-1]["gaia"]
                < comparison[key]["holdouts"][-1]["linear"])
    out = {
        "outer_period_days": float(orbit.period), "outer_period_catalogue_error_days": float(orbit.period_error),
        "astrometric_semimajor_axis_mas": float(orbit.semi_major_axis),
        "astrometric_semimajor_axis_au": float(photocenter_au),
        "astrometric_projection_scale_seconds": float(photocenter_au * incline * AU_LIGHT_SECONDS),
        "primary_timing_baseline_days": float(primary.midpoint.max() - primary.midpoint.min()),
        "ltte_projected_binary_orbit_au_conditional": float(projected_au),
        "ltte_mass_function_solar_conditional": float(f),
        "ltte_velocity_amplitude_km_s_conditional": float(k),
        "timing_sensitivity": comparison, "timing_only_fixed_shape_period_search": independent_period,
        "source_separations_arcsec": [q["distance_from_binary_arcsec"] for q in positions],
    }
    output.mkdir(parents=True, exist_ok=True)
    (output / "results.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    alternate = edge[(edge.flux == "PDCSAP_FLUX") & (edge.family == "erf")]
    figure(references, sector_times(alternate), fits, orbit, output / "eclipse-delays.png", result["holdouts"])
    print(f"Verified {comparison['pdc']['eclipses']} primary eclipses in {result['sectors']} TESS sectors")
    print(f"Gaia period {orbit.period:.3f} d. TESS fitted light-time scale {fit_scale:.1f} s")
    for test in result["holdouts"]:
        print(f"{test['campaign']} holdout RMS: {test['linear']:.1f} s constant period, "
              f"{test['quadratic']:.1f} s period drift, {test['gaia']:.1f} s Gaia orbit")
    print(f"Timing-only fixed-shape search: {independent_period['period_days']:.1f} d, "
          f"shift {independent_period['equivalent_shift_days']:.1f} d")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--data", type=Path, default=ROOT / "data")
    cli.add_argument("--output", type=Path, default=ROOT / "replay")
    cli.add_argument("--compare-archive", action="store_true")
    args = cli.parse_args()
    if args.compare_archive:
        compare_replayed_timings(args.data, ROOT / "data")
    analyze(args.data, args.output)
