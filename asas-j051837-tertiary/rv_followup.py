"""Audit Gaia's independent velocity channel and compute conditional companion masses."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from astropy import units as u
from astropy.time import Time
import numpy as np
import pandas as pd
import requests
from scipy.optimize import brentq, minimize

from verify import AU_LIGHT_SECONDS, BASE_EPOCH, BASE_PERIOD, DAY_SECONDS, ROOT, gaia_shape, season_test, sector_times

DATA = ROOT / "data/radial-velocity"
SOURCE = 4763215458223067136
GAIA_ZERO = 2455197.5
GAIA_REFERENCE = 2457936.875
T_DOF = 4
SOLAR_PER_JUPITER = (u.M_jup / u.M_sun).to(1)


def fetch(name, archive):
    row = pd.read_csv(DATA / "archives.csv").set_index("name").loc[name]
    archive.mkdir(parents=True, exist_ok=True)
    path = DATA / name if (DATA / name).exists() else archive / name
    if not path.exists():
        response = requests.get(row.url, timeout=(10, 90))
        response.raise_for_status()
        if sha256(response.content).hexdigest() != row.sha256:
            raise ValueError(f"Unexpected archive file: {name}")
        path.write_bytes(response.content)
    if sha256(path.read_bytes()).hexdigest() != row.sha256:
        raise ValueError(f"Checksum differs for {name}")
    return path


def orbital_velocity(tcb, orbit):
    mean = (2 * np.pi * (tcb - orbit.t_periastron) / orbit.period + np.pi) % (2 * np.pi) - np.pi
    eccentric = np.asarray(mean).copy()
    for _ in range(12):
        eccentric -= ((eccentric - orbit.eccentricity * np.sin(eccentric) - mean)
                      / (1 - orbit.eccentricity * np.cos(eccentric)))
    true = np.arctan2(np.sqrt(1 - orbit.eccentricity**2) * np.sin(eccentric),
                      np.cos(eccentric) - orbit.eccentricity)
    omega = np.deg2rad(orbit.arg_periastron)
    return np.cos(true + omega) + orbit.eccentricity * np.cos(omega)


def photocenter_mass(a_reflex, outer_period_years, binary_mass):
    f = a_reflex**3 / outer_period_years**2
    if binary_mass == 0:
        return f
    return brentq(lambda mass: mass**3 / (binary_mass + mass)**2 - f, 0, 10)


def mass_scenarios(orbit, scale):
    years = orbit.period / 365.25
    incl = np.sin(np.deg2rad(orbit.inclination))
    a0 = orbit.semi_major_axis / orbit.parallax
    a_timing = abs(scale) / (incl * AU_LIGHT_SECONDS)
    table = []
    for binary_mass in (0.8, 1.3, 2.0, 3.0):
        mass_time = photocenter_mass(a_timing, years, binary_mass)
        rel = ((binary_mass + mass_time) * years**2)**(1 / 3)
        table.append({
            "inner_binary_mass_solar": binary_mass,
            "timing_mass_solar": mass_time,
            "dark_astrometric_mass_solar": photocenter_mass(a0, years, binary_mass),
            "third_light_fraction_required": (a0 + a_timing) / rel,
        })
    dark_floor = photocenter_mass(a0, years, 0)
    pessimistic_a0 = ((orbit.semi_major_axis - 3 * orbit.semi_major_axis_error)
                      / (orbit.parallax + 3 * orbit.parallax_error))
    pessimistic_period = (orbit.period + 3 * orbit.period_error) / 365.25
    pessimistic_floor = photocenter_mass(pessimistic_a0, pessimistic_period, 0)
    planet_mass = 13 * SOLAR_PER_JUPITER
    a_planet = planet_mass / (1.3 + planet_mass) * ((1.3 + planet_mass) * years**2)**(1 / 3)
    slow = 90.0 / (incl * AU_LIGHT_SECONDS)
    return {
        "timing_scale_seconds": float(scale), "photocenter_au": float(a0),
        "timing_barycenter_axis_au": float(a_timing),
        "dark_mass_floor_zero_host_jupiter": float(dark_floor / SOLAR_PER_JUPITER),
        "dark_floor_jupiter_with_three_sigma_shifts": float(pessimistic_floor / SOLAR_PER_JUPITER),
        "planet_13_jupiter_1p3_host_photocenter_mas": float(a_planet * orbit.parallax),
        "planet_13_jupiter_1p3_host_light_travel_seconds": float(a_planet * incl * AU_LIGHT_SECONDS),
        "inner_mass_for_13_jupiter_at_90_seconds_solar": float(
            np.sqrt(planet_mass**3 / (slow**3 / years**2)) - planet_mass),
        "inner_1p3_timing_range_90_to_main_seconds_solar": [
            photocenter_mass(slow, years, 1.3), photocenter_mass(a_timing, years, 1.3)],
        "example_masses": table,
    }


def solve_velocity(y, error, inner, outer, fixed_k=None):
    """Student-t fit with extra per-measurement scatter and a common long-period shift."""
    def loss(q):
        gamma, k1, k2, k_out, log_jitter = q
        prediction = gamma + k_out * outer[:, None] + inner[:, None] * np.array([-k1, k2])
        noise = np.hypot(error, np.exp(log_jitter))
        z = (y - prediction) / noise
        return np.sum((T_DOF + 1) * np.log1p(z**2 / T_DOF) + 2 * np.log(noise))

    interval = (-90, 90) if fixed_k is None else (fixed_k, fixed_k)
    bounds = [(-100, 100), (0, 180), (0, 180), interval, (np.log(0.05), np.log(200))]
    initial = [0, 65, 65, 0 if fixed_k is None else fixed_k, np.log(20)]
    fit = minimize(loss, initial, method="L-BFGS-B", bounds=bounds,
                   options={"ftol": 1e-11, "maxiter": 500})
    if not fit.success:
        raise RuntimeError(f"Velocity fit failed: {fit.message}")
    return fit


def rv_test(frame, orbit, timing_coefficients):
    frame = frame.sort_values("obs_time_rv")
    valid = frame.rv_validity_flag_primary & frame.rv_validity_flag_secondary
    frame = frame[valid]
    # Gaia DR4 provides BJD(TCB) - JD(J2010.0). The correction column
    # records a shift already applied by the RVS pipeline.
    time_j10 = frame.obs_time_rv.to_numpy()
    btjd_time = Time(GAIA_ZERO, time_j10, format="jd", scale="tcb").tdb
    btjd = (btjd_time.jd1 - 2457000) + btjd_time.jd2
    outer = orbital_velocity(time_j10 + (GAIA_ZERO - GAIA_REFERENCE), orbit)
    lifetime = timing_coefficients[2] * DAY_SECONDS**-1
    corrected = btjd - lifetime * gaia_shape(time_j10 + GAIA_ZERO - GAIA_REFERENCE, orbit)
    inner_period = BASE_PERIOD + timing_coefficients[1] / (200 * DAY_SECONDS)
    epoch = BASE_EPOCH + (timing_coefficients[0] - 1.1 * timing_coefficients[1]) / DAY_SECONDS
    inner = np.sin(2 * np.pi * (corrected - epoch) / inner_period)
    y = frame[["radial_velocity_primary", "radial_velocity_secondary"]].to_numpy()
    error = frame[["radial_velocity_primary_error", "radial_velocity_secondary_error"]].to_numpy()
    groups = np.cumsum(np.r_[False, np.diff(time_j10) > 0.5])
    reorder = (y[:, 0] > y[:, 1]) == (inner > 0)
    cases = [
        ("all_as_published", np.ones(len(y), bool), np.zeros(len(y), bool)),
        ("quadrature_as_published", abs(inner) > 0.6, np.zeros(len(y), bool)),
        ("quadrature_phase_ordered", abs(inner) > 0.6, reorder),
    ]
    report = {}
    for name, keep, reverse in cases:
        velocity = np.where(reverse[:, None], y[:, ::-1], y)[keep]
        sigma = np.where(reverse[:, None], error[:, ::-1], error)[keep]
        x, h, grp = inner[keep], outer[keep], groups[keep]
        arguments = (velocity, sigma, x, h)
        fit = solve_velocity(*arguments)
        null = solve_velocity(*arguments, fixed_k=0)
        center = fit.x[3]

        def profile(k):
            return solve_velocity(*arguments, fixed_k=k).fun - fit.fun - 3.841459

        ci = [brentq(profile, -90, center), brentq(profile, center, 90)]
        leave = []
        for unique in np.unique(grp):
            sample = grp != unique
            leave.append(solve_velocity(velocity[sample], sigma[sample], x[sample], h[sample]).x[3])
        report[name] = {
            "transits": len(h), "nights": len(np.unique(grp)),
            "k_outer_signed_km_s": float(center), "conditional_profile_interval_km_s": ci,
            "twice_log_likelihood_gain": float(null.fun - fit.fun),
            "jitter_km_s": float(np.exp(fit.x[-1])),
            "leave_one_night_km_s": [min(leave), max(leave)],
        }
    return report


def check(archive, output, download):
    catalog = pd.read_csv(DATA / "gaia-double.csv", dtype={"is_reordered": "boolean"})
    if download:
        released = pd.read_parquet(fetch("rvs-double.parquet", archive),
                                   filters=[("source_id", "=", SOURCE)], columns=list(catalog.columns))
        released["is_reordered"] = released.is_reordered.astype("boolean")
        pd.testing.assert_frame_equal(released.sort_values("transit_id").reset_index(drop=True),
                                      catalog.sort_values("transit_id").reset_index(drop=True),
                                      check_dtype=False)
        print("Re-extracted 19 Gaia RVS transits from the public catalogue shard")
    assert catalog.source_id.eq(SOURCE).all() and len(catalog) == 19
    assert catalog.is_reordered.isna().all()
    orbital = pd.read_csv(ROOT / "data/gaia-orbit.csv").iloc[0]
    assert orbital.rv_used == 0
    timing = pd.read_csv(ROOT / "data/trapezoid-times.csv")
    medians = sector_times(timing[(timing.flux == "pdc") & timing.use & (timing.kind == 0)])
    fit, coeff = season_test(medians, orbital)
    rv = rv_test(catalog, orbital, coeff["gaia"])
    masses = mass_scenarios(orbital, fit["gaia_scale_seconds"])
    photometry = json.loads((DATA / "infrared-photometry.json").read_text())
    distance_modulus = 5 * np.log10(100 / orbital.parallax)
    system_ks = photometry["twomass_ks_mag"] - distance_modulus
    dwarf_ks = -2.5 * np.log10(sum(
        10**(-0.4 * value) for value in photometry["dwarf_absolute_ks_mag"].values()))
    masses["system_absolute_ks_without_extinction"] = float(system_ks)
    masses["normal_k4v_k7v_pair_absolute_ks"] = float(dwarf_ks)
    assert 1.08 < system_ks < 1.10 and 2.65 < dwarf_ks - system_ks < 2.67
    rave = pd.read_csv(DATA / "rave-catalog.csv")
    assert len(rave) == 2 and rave["Nrep"].eq(2).all() and rave.ID.nunique() == 1
    print("RAVE has two ground-based visits of this source")
    for key, case in rv.items():
        k = case["k_outer_signed_km_s"]
        lo, hi = case["conditional_profile_interval_km_s"]
        assert lo < 0 < hi and lo < 4.7 < hi and lo < -4.7 < hi
        print(f"Gaia {key}: K={k:.1f} km/s, conditional profile [{lo:.1f}, {hi:.1f}] km/s")
    assert 25.4 < masses["dark_mass_floor_zero_host_jupiter"] < 25.7
    assert masses["dark_floor_jupiter_with_three_sigma_shifts"] > 22
    assert masses["inner_mass_for_13_jupiter_at_90_seconds_solar"] < 0.04
    row = masses["example_masses"][1]
    print(f"At 1.3 solar masses for the inner binary, timing gives {row['timing_mass_solar']:.3f}, "
          f"and dark astrometry gives {row['dark_astrometric_mass_solar']:.3f} solar masses")
    output.mkdir(parents=True, exist_ok=True)
    (output / "rv-followup.json").write_text(
        json.dumps({"gaia_rv": rv, "mass_scenarios": masses}, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=ROOT / "archive")
    parser.add_argument("--output", type=Path, default=ROOT / "replay")
    parser.add_argument("--download", action="store_true")
    args = parser.parse_args()
    check(args.archive, args.output, args.download)
