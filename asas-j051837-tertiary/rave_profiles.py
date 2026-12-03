"""Check whether two RAVE spectra resolve stable velocity components."""
import argparse
import json
from pathlib import Path

from astropy.io import fits
import numpy as np
from scipy.ndimage import gaussian_filter1d, percentile_filter
from scipy.optimize import differential_evolution

from rv_followup import DATA, fetch
from verify import ROOT

LIGHT_SPEED = 299792.458
CA_TRIPLET = np.array([8498.02, 8542.09, 8662.14])


def phoenix_templates(archive):
    wave = fits.getdata(fetch("wave.fits", archive))
    window = (wave > 8400) & (wave < 8830)
    air_wave = wave[window] / 1.0002747
    log_wave = np.arange(np.log(air_wave[0] + 0.01), np.log(air_wave[-1] - 0.01), 1 / LIGHT_SPEED)
    templates = []
    for name in ("phe4500.fits", "phe3600.fits"):
        grid = np.interp(np.exp(log_wave), air_wave, fits.getdata(fetch(name, archive))[window])
        continuum = gaussian_filter1d(percentile_filter(grid, 85, size=1001)[::8], 28)
        templates.append(grid / np.interp(np.arange(len(grid)), 8 * np.arange(len(continuum)), continuum))
    return log_wave, np.asarray(templates)


def fit_templates(wave, flux, error, log_wave, profiles):
    """Fit Doppler shifts and linear continuum coefficients on one wavelength mask."""
    log_observed = np.log(wave)
    scaled = (wave - 8603) / 150
    continuum = np.polynomial.polynomial.polyvander(scaled, 4)
    sigma = np.hypot(error, 0.011)
    y = flux / sigma

    def objective(velocities, components, return_weights=False):
        absorption = [np.interp(log_observed - velocity / LIGHT_SPEED, log_wave, profiles[i]) - 1
                      for i, velocity in zip(components, velocities, strict=True)]
        design = np.column_stack([continuum, *absorption]) / sigma[:, None]
        coefficients = np.linalg.lstsq(design, y, rcond=None)[0]
        weights = coefficients[-len(components):]
        if np.any(weights < 0):
            return 1e6 + float(np.sum(weights**2))
        cost = float(np.sum((y - design @ coefficients)**2))
        return (cost, weights.tolist()) if return_weights else cost

    def fit(indices):
        return differential_evolution(lambda v: objective(v, indices),
                                      [(-185, 185)] * len(indices), rng=7, tol=1e-7)

    single = min([fit([0]), fit([1])], key=lambda result: result.fun)
    double = fit([0, 1])
    _, weights = objective(double.x, [0, 1], return_weights=True)
    return {
        "pixels": len(flux),
        "single_velocity_template_frame_km_s": float(single.x[0]),
        "double_velocity_template_frame_km_s": double.x.tolist(),
        "double_absorption_weights": weights,
        "chi2_reduction": float(single.fun - double.fun),
        "double_chi2_per_pixel": float(double.fun / len(flux)),
    }


def remeasure(archive, output):
    template_wave, template_flux = phoenix_templates(archive)
    results = {}
    for path in sorted(DATA.glob("RAVE*.fits")):
        with fits.open(fetch(path.name, archive)) as hdul:
            header = hdul["SPECTRUM"].header
            n = np.arange(len(hdul["SPECTRUM"].data))
            wave = header["CRVAL1"] + (n + 1 - header["CRPIX1"]) * header["CDELT1"]
            flux = np.asarray(hdul["SPECTRUM"].data, dtype=float)
            error = np.asarray(hdul["ERROR"].data, dtype=float)
        valid = (wave > 8443) & (wave < 8765) & (error > 0) & (flux > 0)
        distance = np.min(abs(wave[:, None] - CA_TRIPLET), axis=1)
        tests = {}
        for width in (18, 27):
            profiles = gaussian_filter1d(template_flux, sigma=width, axis=1)
            for name, mask in (("full", valid), ("no_ca_cores", valid & (distance > 6)),
                               ("ca_windows", valid & (distance < 12))):
                result = fit_templates(wave[mask], flux[mask], error[mask], template_wave, profiles)
                tests[f"{width}_{name}"] = result
        assert tests["18_full"]["chi2_reduction"] > 100
        assert tests["18_no_ca_cores"]["chi2_reduction"] < 15
        results[path.stem] = tests
        full, masked = tests["18_full"], tests["18_no_ca_cores"]
        print(f"{path.stem}: two-template delta chi2 {full['chi2_reduction']:.1f} across the range, "
              f"{masked['chi2_reduction']:.1f} with Ca cores masked", flush=True)
    output.mkdir(parents=True, exist_ok=True)
    (output / "rave-profiles.json").write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=ROOT / "archive")
    parser.add_argument("--output", type=Path, default=ROOT / "replay")
    args = parser.parse_args()
    remeasure(args.archive, args.output)
