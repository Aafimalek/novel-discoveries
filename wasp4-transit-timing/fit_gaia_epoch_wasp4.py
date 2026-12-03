"""Test the published WASP-4 outer-orbit templates on Gaia DR4 CCD astrometry."""
import argparse
import hashlib
import json
from pathlib import Path

import numpy as np
from astropy.constants import au
from astropy.io import fits
from astropy.time import Time, TimeDelta

from check_joint_timing_shape import ECC, K_OUTER, OMEGA, P_OUTER, TC_OUTER, mean_at_conjunction

SOURCE_ID = 6535499658122055552
PARALLAX_MAS = 3.6341710217604066
DR4_TCB_ZERO = Time("2010-01-01T00:00:00", scale="tcb")
INCLINATIONS = [10, 20, 30, 45, 60, 75, 90, 105, 120, 135, 150, 160, 170]
NODES = np.arange(0, 360, 2)
CONVENTIONS = {"printed_eq3": 0., "edge_on_conjunction": mean_at_conjunction()}
TRIALS = 4096
FIELDS = ("obs_time_tcb", "obs_time_bary_corr", "scan_pos_angle", "parallax_factor_al",
          "colour_factor_al", "centroid_pos_al", "centroid_pos_error_al", "used_by_agis_al")


def read_data(path):
    with fits.open(path, checksum=True) as hdul:
        rows = hdul[1].data
        if set(rows["source_id"]) != {SOURCE_ID} or len(set(rows["transit_id"])) != len(rows):
            raise ValueError("Unexpected Gaia source or repeated transit")
        groups = [len(row["obs_time_tcb"]) for row in rows]
        per_transit = {"obs_time_bary_corr", "parallax_factor_al"}
        data = {field: np.repeat(rows[field], groups) if field in per_transit
                else np.concatenate(rows[field]) for field in FIELDS}
        transit = np.repeat(np.arange(len(rows)), groups)
        n_transits = len(rows)
    use = data.pop("used_by_agis_al").astype(bool)
    if any(not np.isfinite(values[use]).all() for values in data.values()):
        raise ValueError("Non-finite AGIS CCD observations")
    data = {key: value[use] for key, value in data.items()}
    if np.any(data["centroid_pos_error_al"] <= 0):
        raise ValueError("Nonpositive along-scan error")
    return data, transit[use], n_transits, len(use)


def orbit_cube(time_btjd, angle, projected_mas):
    result = []
    theta = angle[:, None]
    node = np.deg2rad(NODES[None, :])
    for phase in CONVENTIONS.values():
        mean = 2*np.pi*(time_btjd-TC_OUTER)/P_OUTER + phase
        ecc = mean.copy()
        for _ in range(8):
            ecc -= (ecc-ECC*np.sin(ecc)-mean)/(1-ECC*np.cos(ecc))
        if not np.allclose(ecc-ECC*np.sin(ecc), mean, rtol=0, atol=1e-12):
            raise ValueError("Kepler solver failed")
        x = np.cos(ecc)-ECC
        y = np.sqrt(1-ECC**2)*np.sin(ecc)
        along_node = (x*np.cos(OMEGA)-y*np.sin(OMEGA))[:, None]
        across_node = (x*np.sin(OMEGA)+y*np.cos(OMEGA))[:, None]
        for inc_deg in INCLINATIONS:
            inc = np.deg2rad(inc_deg)
            # Omega is east of north. The across-node component is foreshortened.
            projected = along_node*np.cos(theta-node) + across_node*np.cos(inc)*np.sin(theta-node)
            result.append(projected_mas/np.sin(inc)*projected)
    return np.concatenate(result, axis=1)


def whiten(matrix, sigma, transit, floor):
    scaled = np.empty_like(matrix, dtype=float)
    for visit in np.unique(transit):
        block = transit == visit
        covariance = np.diag(sigma[block]**2) + floor**2
        scaled[block] = np.linalg.solve(np.linalg.cholesky(covariance), matrix[block])
    return scaled


def model_result(x, y, sigma, transit, templates, floor, trials):
    block = whiten(np.column_stack((x, y, templates)), sigma, transit, floor)
    n_params = x.shape[1]
    xw, yw, tw = block[:, :n_params], block[:, n_params], block[:, n_params+1:]
    q, r = np.linalg.qr(xw)
    beta = np.linalg.solve(r, q.T @ yw)
    residuals = yw-q@(q.T@yw)
    signals = tw-q@(q.T@tw)
    norm2 = np.sum(signals**2, axis=0)
    dots = residuals @ signals
    change = 2*dots-norm2
    # Change is chi2(single star) minus chi2(fixed reflex orbit).
    cells = change.reshape(len(CONVENTIONS), len(INCLINATIONS), len(NODES))
    norm_cells = norm2.reshape(cells.shape)
    by_phase = {}
    for k, phase in enumerate(CONVENTIONS):
        by_phase[phase] = []
        for j, inc in enumerate(INCLINATIONS):
            best_node = cells[k, j].argmax()
            by_phase[phase].append({
                "inclination_deg": inc,
                "best_node_deg": int(NODES[best_node]),
                "best_delta_chi2": float(cells[k, j, best_node]),
                "expected_snr_range": np.sqrt([norm_cells[k, j].min(), norm_cells[k, j].max()]).tolist(),
            })
    best = int(np.argmax(change))
    k, j, l = np.unravel_index(best, cells.shape)
    # A single sign per FoV transit preserves within-transit residual correlations.
    grouped = np.stack([residuals[transit == visit] @ signals[transit == visit]
                        for visit in np.unique(transit)])
    maxima = np.max(2*(trials @ grouped)-norm2, axis=1)
    empirical_p = (1+np.count_nonzero(maxima >= change[best]))/(len(maxima)+1)
    # Adding a known template before the nuisance projection must increase its fitted amplitude by one.
    injected_shift = ((residuals+signals[:, best]) @ signals[:, best]-dots[best])/norm2[best]
    if not np.isclose(injected_shift, 1, rtol=0, atol=1e-10):
        raise ValueError("The template projection failed the injection check")
    return {
        "parameters": beta.tolist(),
        "chi2_without_orbit": float(residuals @ residuals),
        "rms_residual_mas": float(np.std(y-x@beta)),
        "common_noise_floor_mas": floor,
        "max_delta_chi2": float(change[best]),
        "maximum_phase": tuple(CONVENTIONS)[k],
        "maximum_inclination_deg": INCLINATIONS[j],
        "maximum_node_deg": int(NODES[l]),
        "max_statistic_signflip_p": empirical_p,
        "phase_readings": by_phase,
        "injected_amplitude_difference": float(injected_shift),
    }


def analyze(path):
    data, transit, all_visits, all_rows = read_data(path)
    # Hash the numerical inputs as well as the FITS file, which includes archive-generated headers.
    measurement_hash = hashlib.sha256(transit.astype("<i8").tobytes())
    for name, values in sorted(data.items()):
        dtype = "<i8" if name == "obs_time_tcb" else "<f8"
        measurement_hash.update(name.encode("ascii") + values.astype(dtype).tobytes())
    time = DR4_TCB_ZERO + TimeDelta(
        (data["obs_time_tcb"]+data["obs_time_bary_corr"])*1e-9, format="sec", scale="tcb")
    angle = np.deg2rad(data["scan_pos_angle"])
    dt = time.tcb.jyear-2017.5
    sine, cosine = np.sin(angle), np.cos(angle)
    x = np.column_stack((sine, cosine, data["parallax_factor_al"], dt*sine, dt*cosine,
                         data["colour_factor_al"]))
    y, sigma = data["centroid_pos_al"], data["centroid_pos_error_al"]
    projected_mas = K_OUTER*P_OUTER*86400*np.sqrt(1-ECC**2)/(2*np.pi*au.value)*PARALLAX_MAS
    templates = orbit_cube(time.tdb.jd-2457000., angle, projected_mas)
    n_visits = len(np.unique(transit))
    rng = np.random.default_rng(20261203)
    trials = 2*rng.integers(0, 2, size=(TRIALS, n_visits))-1
    return {
        "source_id": str(SOURCE_ID),
        "source": "ESA Gaia DR4 DataLink EPOCH_ASTROMETRY, VALID_DATA=false",
        "input_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "observations_sha256": measurement_hash.hexdigest(),
        "reference_epoch_jyear_tcb": 2017.5,
        "data_dates_tcb": [time.min().isot, time.max().isot],
        "visits_all": all_visits, "ccds_all": all_rows,
        "visits_used": n_visits, "ccds_used": len(y),
        "parameter_order": ["east_mas", "north_mas", "parallax_mas",
                            "pm_east_masyr", "pm_north_masyr", "color_nuisance"],
        "error_quantiles_mas": np.quantile(sigma, [.1, .5, .9]).tolist(),
        "projected_semimajor_mas": projected_mas,
        "node_step_deg": 2,
        "signflip_trials": TRIALS,
        "trials_seed": 20261203,
        "fits": {
            "5p_independent": model_result(x[:, :5], y, sigma, transit, templates, 0., trials),
            **{f"6p_floor_{floor:.2f}": model_result(x, y, sigma, transit, templates, floor, trials)
               for floor in (0., .03, .06)},
        },
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fits", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    result = analyze(args.fits)
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n", encoding="utf-8")
    for name, fit in result["fits"].items():
        print(name, fit["parameters"], fit["max_delta_chi2"], fit["max_statistic_signflip_p"])
