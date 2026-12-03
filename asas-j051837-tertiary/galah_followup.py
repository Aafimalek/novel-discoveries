"""Remeasure the four GALAH cameras and infer a conditional mass scale."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from astropy import units as u
from astropy.constants import G, M_sun
from astropy.coordinates import EarthLocation, SkyCoord
from astropy.io import fits
from astropy.time import Time
from astropy.utils import iers
import numpy as np
import pandas as pd
import requests
from scipy.ndimage import gaussian_filter1d
from scipy.optimize import brentq, least_squares, minimize

from rv_followup import DATA as RV_DATA
from rv_followup import GAIA_REFERENCE, GAIA_ZERO, photocenter_mass
from verify import AU_LIGHT_SECONDS, BASE_EPOCH, BASE_PERIOD, ROOT, gaia_shape, season_test
from verify import sector_times, tcb_from_btjd

DATA = ROOT / "data/galah"
C = 299792.458
MASKS = {"B": [(4851, 4870)], "V": [], "R": [(6552, 6572), (6706, 6709)],
         "I": [(7585, 7712), (7770, 7778)]}
WIDTHS = np.array([6, 10, 15, 20, 25, 31, 38])
MAIN = ("4700-3.5", "4400-3.5")
ALTERNATE = ("4700-3.5", "4100-4.5")
THIRD = "4400-4.5"
SOURCE = "171227003101126"


def load_url(row, archive):
    archive.mkdir(parents=True, exist_ok=True)
    path = archive / row.filename
    if not path.exists():
        response = requests.get(row.url, timeout=(10, 60))
        response.raise_for_status()
        if not response.content.startswith(b"SIMPLE"):
            raise ValueError(f"Archive did not return a FITS file for {row.filename}")
        path.write_bytes(response.content)
    return path


def camera_data(path, band):
    with fits.open(path, checksum=True) as hdu:
        header = hdu[0].header
        if header["OBJECT"] != SOURCE or header["BAND"] != band:
            raise ValueError(f"Wrong GALAH product for camera {band}")
        flux = np.asarray(hdu[0].data, dtype=float)
        pixel = np.arange(len(flux)) + 1 - header["CRPIX1"]
        wave = header["CRVAL1"] + pixel * header["CDELT1"] * header["PC1_1"]
        mid = float(header["TMID"])
    return wave, flux, mid


def camera_hash(wave, flux, mid):
    """Hash data and time, excluding the archive delivery timestamp in HISTORY."""
    values = np.r_[mid, wave, flux]
    return sha256(values.astype(">f8").tobytes()).hexdigest()


def setup_cameras(archive):
    manifest = pd.read_csv(DATA / "archive-products.csv")
    raw = {}
    cameras = {}
    times = {}
    for row in manifest.itertuples(index=False):
        path = load_url(row, archive)
        if row.kind == "spectrum":
            wave, flux, mid = camera_data(path, row.key)
            if camera_hash(wave, flux, mid) != row.sha256:
                raise ValueError(f"Data digest differs for camera {row.key}")
            cameras[row.key] = (wave, flux)
            times[row.key] = mid
        else:
            if sha256(path.read_bytes()).hexdigest() != row.sha256:
                raise ValueError(f"Template digest differs for {row.filename}")
            raw[row.key] = fits.getdata(path)

    prepared = {}
    wave = raw.pop("wave")
    refractive_index = 1 + 1e-8 * (
        8342.13 + 2406030 / (130 - (1e4 / wave)**2) + 15997 / (38.9 - (1e4 / wave)**2))
    air = wave / refractive_index
    for band, (wavelength, flux) in cameras.items():
        selection = (air > wavelength[0] - 15) & (air < wavelength[-1] + 18)
        model_wave = air[selection]
        log_grid = np.arange(np.log(model_wave[0] + 0.01), np.log(model_wave[-1] - 0.01), 1.4 / C)
        templates = {}
        for label, spectrum in raw.items():
            model = np.interp(np.exp(log_grid), model_wave, spectrum[selection])
            templates[label] = [gaussian_filter1d(model, width / 1.4) for width in WIDTHS]
        use = np.isfinite(flux)
        use[:126] = False
        use[-125:] = False
        for low, high in MASKS[band]:
            use &= ~((wavelength > low) & (wavelength < high))
        prepared[band] = (np.log(wavelength), log_grid,
                          flux / gaussian_filter1d(flux, 45) - 1, use, templates)
    return prepared, times


def shift_and_normalize(camera, velocity, template, width):
    observed_wave, grid, _, _, templates = camera
    i = int(np.clip(np.searchsorted(WIDTHS, width) - 1, 0, len(WIDTHS) - 2))
    lower, upper = WIDTHS[i:i + 2]
    fraction = (width - lower) / (upper - lower)
    shifted_wave = observed_wave - velocity / C
    a = np.interp(shifted_wave, grid, templates[template][i])
    b = np.interp(shifted_wave, grid, templates[template][i + 1])
    profile = (1 - fraction) * a + fraction * b
    return profile / gaussian_filter1d(profile, 45) - 1


def fit_profiles(cameras, labels, initial=None):
    n = len(labels)
    if initial is None:
        initial = [39, -49, 20, 10]
    bounds = ([18, -95, 6, 6], [90, -15, 37, 37])
    if n == 3:
        bounds = ([18, -95, -30, 6, 6, 6], [90, -15, 24, 37, 37, 25])

    def residual(parameters, return_weights=False):
        results = []
        weights = {}
        for key, camera in cameras.items():
            _, _, flux, use, _ = camera
            selected = flux[use]
            profiles = [shift_and_normalize(camera, velocity, label, width)[use]
                        for velocity, label, width in zip(parameters[:n], labels, parameters[n:], strict=True)]
            design = np.column_stack([np.ones(len(selected)), *profiles])
            coefficients = np.linalg.lstsq(design, selected, rcond=None)[0]
            results.extend(selected - design @ coefficients)
            # Optical absorption weights must be nonnegative.
            results.extend(5 * np.minimum(0, coefficients[1:]))
            weights[key] = coefficients[1:].tolist()
        return (results, weights) if return_weights else np.array(results)

    fit = least_squares(residual, initial, bounds=bounds, loss="soft_l1",
                        f_scale=0.025, max_nfev=65, diff_step=0.001)
    errors, weights = residual(fit.x, True)
    return {"velocity_km_s": fit.x[:n].tolist(), "width_km_s": fit.x[n:].tolist(),
            "raw_absorption_weights": weights, "residual_rms": float(np.std(errors)),
            "robust_cost": float(fit.cost)}


def timing_orbit():
    collapsed = pd.read_csv(ROOT / "data/trapezoid-times.csv")
    orbit = pd.read_csv(ROOT / "data/gaia-orbit.csv").iloc[0]
    inner = sector_times(collapsed[(collapsed.flux == "pdc") & collapsed.use & (collapsed.kind == 0)])
    _, coefficients = season_test(inner, orbit)
    a, b, t_scale = coefficients["gaia"]
    period = BASE_PERIOD + b / (200 * 86400)
    reference = BASE_EPOCH + (a - 1.1 * b) / 86400
    return orbit, t_scale, period, reference


def mass_scale(mid_mjd, separation):
    """Convert one epoch's velocity difference to a mass on a circular inner orbit."""
    iers.conf.auto_download = False
    site = EarthLocation.from_geodetic(149.0661 * u.deg, -31.2754 * u.deg, 1165 * u.m)
    sky = SkyCoord(79.656557 * u.deg, -58.053296 * u.deg)
    midpoint = Time(mid_mjd, format="mjd", scale="utc", location=site)
    arrival = midpoint.tdb + midpoint.light_travel_time(sky)
    btjd = (arrival.jd1 - 2457000) + arrival.jd2
    orbit, t_scale, period, reference = timing_orbit()
    corrected = btjd - t_scale * gaia_shape(tcb_from_btjd(btjd), orbit) / 86400
    phase = ((corrected - reference) / period) % 1
    amplitude_sum = separation / abs(np.sin(2 * np.pi * phase))
    mass = ((period * u.d) * (amplitude_sum * u.km / u.s)**3 / (2 * np.pi * G * M_sun)).decompose().value
    years = orbit.period / 365.25
    timing_axis = t_scale / (AU_LIGHT_SECONDS * np.sin(np.deg2rad(orbit.inclination)))
    photocenter_axis = orbit.semi_major_axis / orbit.parallax
    timing_mass = photocenter_mass(timing_axis, years, mass)
    relative_axis = ((mass + timing_mass) * years**2)**(1 / 3)
    return {"velocity_separation_km_s": float(separation), "mjd_utc": float(mid_mjd),
            "btjd_tdb": float(btjd), "inner_phase": float(phase),
            "circular_velocity_amplitudes_sum_km_s": float(amplitude_sum),
            "circular_inner_projected_mass_solar": float(mass),
            "timing_mass_solar_for_edge_on_inner": timing_mass,
            "dark_astrometric_mass_solar_for_edge_on_inner": photocenter_mass(photocenter_axis, years, mass),
            "third_light_fraction_if_both_amplitudes_exact": float((timing_axis + photocenter_axis) / relative_axis)}


def gaia_inner_comparison():
    """Compare the relative velocities, which cancel any common outer drift."""
    orbit, t_scale, period, reference = timing_orbit()
    both = pd.read_csv(RV_DATA / "gaia-double.csv")
    both = both[both.rv_validity_flag_primary & both.rv_validity_flag_secondary]
    t_j10 = both.obs_time_rv.to_numpy()
    btjd = Time(GAIA_ZERO, t_j10, format="jd", scale="tcb").tdb.jd - 2457000
    corrected = btjd - t_scale * gaia_shape(t_j10 + GAIA_ZERO - GAIA_REFERENCE, orbit) / 86400
    sine = abs(np.sin(2 * np.pi * (corrected - reference) / period))
    keep = sine > 0.6
    velocity = abs(both.radial_velocity_primary - both.radial_velocity_secondary).to_numpy()[keep]
    sigma = np.sqrt(both.radial_velocity_primary_error**2 + both.radial_velocity_secondary_error**2
                    - 2 * both.covariance_v1_v2).to_numpy()[keep]

    def fit(fixed=None):
        def loss(q):
            noise = np.hypot(sigma, np.exp(q[1]))
            z = (velocity - q[0] * sine[keep]) / noise
            return np.sum(5 * np.log1p(z**2 / 4) + 2 * np.log(noise))
        return minimize(loss, [150 if fixed is None else fixed, 3],
                        bounds=[(20, 300) if fixed is None else (fixed, fixed), (-3, 7)],
                        method="L-BFGS-B")

    best = fit()
    center = best.x[0]

    def profile(amplitude):
        return fit(amplitude).fun - best.fun - 3.84

    return {"transits": int(keep.sum()), "amplitude_sum_km_s": float(center),
            "conditional_profile_km_s": [brentq(profile, 20, center), brentq(profile, center, 300)]}


def run(archive, output, replay):
    report = json.loads((DATA / "results.json").read_text()) if not replay else {}
    if replay:
        cameras, times = setup_cameras(archive)
        report["per_camera"] = {key: fit_profiles({key: cam}, MAIN)
                                for key, cam in cameras.items()}
        for choice, labels in (("preferred", MAIN), ("alternate", ALTERNATE)):
            double = fit_profiles(cameras, labels)
            v1, v2 = double["velocity_km_s"]
            w1, w2 = double["width_km_s"]
            starts = [[v1, v2, v3, w1, w2, 14] for v3 in (-18, 0, 18)]
            triple = min([fit_profiles(cameras, (*labels, THIRD), start) for start in starts],
                         key=lambda result: result["robust_cost"])
            report[choice] = {"double": double, "triple": triple}
        shared_start = [44.9, -50.3, 20.1, 17.9, 8.1, 7.0]
        report["same_primary_template"] = fit_profiles(cameras, (*MAIN, MAIN[0]), shared_start)
        report["three_profiles_per_camera"] = {
            key: fit_profiles({key: cam}, (*MAIN, THIRD), shared_start)
            for key, cam in cameras.items()}
        report["mid_mjd"] = float(np.median(list(times.values())))
    cameras = report["per_camera"]
    separations = [abs(np.diff(row["velocity_km_s"])[0]) for row in cameras.values()]
    mass = mass_scale(report["mid_mjd"], np.median(separations))
    alternate_mass = mass_scale(
        report["mid_mjd"], abs(np.diff(report["preferred"]["triple"]["velocity_km_s"][:2])[0]))
    gaia = gaia_inner_comparison()
    shoulders = [row["velocity_km_s"][2] for row in report["three_profiles_per_camera"].values()]
    catalog = pd.read_csv(DATA / "galah-catalog.csv")
    assert len(catalog) == 1 and str(catalog.sobject_id.iat[0]) == SOURCE
    assert catalog.gaiadr3_source_id.iat[0] == 4763215458223067136
    assert abs(catalog.mjd.iat[0] - report["mid_mjd"]) < 0.002
    assert all(86 < v < 94 for v in separations)
    assert 1.8 < mass["circular_inner_projected_mass_solar"] < 2.1
    assert gaia["conditional_profile_km_s"][0] < mass["circular_velocity_amplitudes_sum_km_s"]
    assert gaia["conditional_profile_km_s"][1] > mass["circular_velocity_amplitudes_sum_km_s"]
    assert all(18 < speed < 24 for speed in shoulders)
    same_template = report["same_primary_template"]
    assert same_template["robust_cost"] <= report["preferred"]["triple"]["robust_cost"]
    if replay and (DATA / "results.json").is_file():
        archived = json.loads((DATA / "results.json").read_text())
        for fits_key in ("per_camera", "three_profiles_per_camera"):
            for camera, fit in report[fits_key].items():
                pinned = archived[fits_key][camera]
                np.testing.assert_allclose(fit["velocity_km_s"], pinned["velocity_km_s"], atol=0.3, rtol=0)
        print("Fresh profile fits reproduce the pinned velocities within 0.3 km/s")
    report["mass_scale"] = mass
    report["preferred_three_profile_mass_scale"] = alternate_mass
    report["gaia_inner_relative_check"] = gaia
    output.mkdir(parents=True, exist_ok=True)
    (output / "galah-followup.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"GALAH four-band separations: {min(separations):.1f} to {max(separations):.1f} km/s")
    print(f"Circular inner M sin^3(i): {mass['circular_inner_projected_mass_solar']:.2f} solar masses")
    print(f"Outer mass at that inner mass: {mass['timing_mass_solar_for_edge_on_inner']:.2f} timing, "
          f"{mass['dark_astrometric_mass_solar_for_edge_on_inner']:.2f} dark astrometry")
    print(f"Conditional third light: {mass['third_light_fraction_if_both_amplitudes_exact']:.1%}")
    print(f"Gaia relative-velocity comparison: {gaia['amplitude_sum_km_s']:.1f} km/s "
          f"from {gaia['transits']} transits")
    print(f"Profile shoulder across the four GALAH arms: {min(shoulders):.1f} to {max(shoulders):.1f} km/s")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--archive", type=Path, default=ROOT / "archive")
    cli.add_argument("--output", type=Path, default=ROOT / "replay")
    cli.add_argument("--replay", action="store_true")
    args = cli.parse_args()
    run(args.archive, args.output, args.replay)
