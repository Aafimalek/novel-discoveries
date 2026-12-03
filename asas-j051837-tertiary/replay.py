"""Replay eclipse timing and source localization from the public FITS products."""
import argparse
import csv
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path

from astropy.coordinates import SkyCoord
from astropy.io import fits
from astropy import units as u
import numpy as np
import pandas as pd
import pyarrow.parquet as pq
import requests
from scipy.ndimage import gaussian_filter1d
from scipy.optimize import least_squares
from scipy.signal import find_peaks
from scipy.special import erf
from scipy.stats import binned_statistic

from difference_image import localize

ROOT = Path(__file__).resolve().parent
SOURCE = 4763215458223067136
FOLD_EPOCH = 1415.0515741756315
FOLD_PERIOD = 5.487883400060617
EDGE_EPOCH = 1414.848
EDGE_PERIOD = 5.490904


def fetch_archive(archive):
    archive.mkdir(parents=True, exist_ok=True)
    with (ROOT / "data/archive-products.csv").open() as stream:
        products = list(csv.DictReader(stream))

    def fetch(row):
        path = archive / row["name"]
        if not path.exists():
            result = requests.get(row["url"], timeout=(10, 60))
            result.raise_for_status()
            if sha256(result.content).hexdigest() != row["sha256"]:
                raise ValueError(f"Archive digest differs for {path.name}")
            path.write_bytes(result.content)
        if sha256(path.read_bytes()).hexdigest() != row["sha256"]:
            raise ValueError(f"Archive digest differs for {path.name}")

    with ThreadPoolExecutor(max_workers=5) as pool:
        list(pool.map(fetch, products))
    print(f"Verified {len(products)} archive inputs", flush=True)


def read_light_curve(path):
    with fits.open(path) as hdul:
        primary = hdul[0].header
        time_header = hdul[1].header
        if (primary["TICID"] != 382069435 or time_header["TIMESYS"] != "TDB"
                or time_header["BJDREFI"] != 2457000 or time_header["BJDREFF"] != 0):
            raise ValueError(f"Unexpected target or time reference in {path.name}")
        tab = hdul[1].data
        valid = (tab["QUALITY"] == 0) & np.isfinite(tab["TIME"] + tab["SAP_FLUX"] + tab["PDCSAP_FLUX"])
        time = np.array(tab["TIME"][valid])
        fluxes = {}
        for key, column in (("sap", "SAP_FLUX"), ("pdc", "PDCSAP_FLUX")):
            flux = np.asarray(tab[column][valid], dtype=float)
            fluxes[key] = flux / np.median(flux)
    return primary["SECTOR"], time, fluxes


def folded_centers(time, pdc):
    bins = np.linspace(-0.052, 0.948, 501)
    phase = ((time - FOLD_EPOCH) / FOLD_PERIOD + 0.052) % 1 - 0.052
    binned = binned_statistic(phase, pdc, statistic="median", bins=bins).statistic
    smoothed = gaussian_filter1d(np.nan_to_num(binned, nan=1.0), 2)
    peaks = find_peaks(-smoothed, distance=110, prominence=0.013)[0]
    chosen = peaks[np.argsort(smoothed[peaks])[:2]]
    return np.sort((bins[:-1] + bins[1:])[chosen] / 2)


def trapezoid(time, flux, kind, order):
    def model(q):
        center, width, fraction, depth, offset, slope = q[:6]
        eclipse = np.clip((width - abs(time - center)) / (width * fraction), 0, 1)
        prediction = offset + slope * time - depth * eclipse
        if order == 2:
            prediction += q[6] * time**2
        return prediction

    lower = [-0.20, 0.075, 0.025, 0.008, 0.40, -3]
    upper = [0.20, 0.310, 0.999, 0.65, 1.65, 3]
    start = [0, 0.205, 0.15 if kind == 0 else 0.8,
             0.17 if kind == 0 else 0.07, np.median(flux), 0]
    if order == 2:
        lower.append(-6)
        upper.append(6)
        start.append(0)
    fit = least_squares(lambda q: model(q) - flux, start, bounds=(lower, upper),
                        loss="soft_l1", f_scale=0.004, ftol=1e-8)
    center, width, fraction, depth = fit.x[:4]
    mad = 1.4826 * np.median(abs(fit.fun - np.median(fit.fun)))
    covariance = np.linalg.pinv(fit.jac.T @ fit.jac) * mad**2
    edge_span = max(0.012, width * fraction * 0.42)
    ingress = abs(time - center + width * (1 - fraction / 2)) < edge_span
    egress = abs(time - center - width * (1 - fraction / 2)) < edge_span
    use = (fit.success and depth > max(0.018, 4 * mad) and abs(center) < 0.19
           and 0.076 < width < 0.307 and ingress.sum() >= 10 and egress.sum() >= 10)
    return center, np.sqrt(covariance[0, 0]) * 86400, width, depth, mad, use


def trapezoid_records(sector, time, fluxes):
    centers = folded_centers(time, fluxes["pdc"])
    if len(centers) != 2:
        return
    for kind, phase in enumerate(centers):
        anchor = FOLD_EPOCH + FOLD_PERIOD * phase
        first = int(np.ceil((time[0] - 0.25 - anchor) / FOLD_PERIOD))
        last = int(np.floor((time[-1] + 0.25 - anchor) / FOLD_PERIOD))
        for cycle in range(first, last + 1):
            predicted = anchor + FOLD_PERIOD * cycle
            selection = abs(time - predicted) < 0.48
            x = time[selection] - predicted
            if (len(x) < 180 or np.sum(x < -0.22) < 32 or np.sum(x > 0.22) < 32
                    or np.sum(abs(x) < 0.05) < 36):
                continue
            for label, order in (("sap", 2), ("pdc", 2), ("sap", 1), ("pdc", 1)):
                center, *values = trapezoid(x, fluxes[label][selection], kind, order)
                name = label if order == 2 else label + "-linear"
                yield sector, kind, cycle, name, predicted + center, *values


def fit_edge(x, flux, side, family):
    def model(q):
        crossing, width, depth, baseline, slope = q
        z = (x - crossing) / width
        shape = (1 + erf(z)) / 2 if family == "erf" else np.clip(0.5 + z, 0, 1)
        return baseline + slope * x + side * depth * shape

    fit = least_squares(lambda q: model(q) - flux,
                        [0, 0.013, 0.18, np.median(flux) - side * 0.09, 0],
                        bounds=([-0.041, 0.002, 0.06, 0.6, -5],
                                [0.041, 0.047, 0.41, 1.3, 5]),
                        loss="soft_l1", f_scale=0.002)
    crossing, _, depth, _, _ = fit.x
    if fit.success and abs(crossing) <= 0.039 and depth >= 0.068:
        return crossing, depth
    return None


def edge_records(sector, time, fluxes):
    first = int(np.ceil((time[0] - EDGE_EPOCH) / EDGE_PERIOD))
    last = int(np.floor((time[-1] - EDGE_EPOCH) / EDGE_PERIOD))
    for label, flux in fluxes.items():
        # Match the columns of the cached timing table.
        source = {"sap": "SAP_FLUX", "pdc": "PDCSAP_FLUX"}[label]
        for cycle in range(first, last + 1):
            epoch = EDGE_EPOCH + cycle * EDGE_PERIOD
            for family in ("erf", "ramp"):
                edges = []
                for side in (-1, 1):
                    predicted = epoch + side * 0.205
                    selection = abs(time - predicted) < 0.065
                    x = time[selection] - predicted
                    if len(x) < 70 or min(np.sum(x < -0.035), np.sum(x > 0.035)) < 15:
                        break
                    result = fit_edge(x, flux[selection], side, family)
                    if result is None:
                        break
                    crossing, depth = result
                    edges.append((predicted + crossing, depth))
                if len(edges) == 2:
                    (t_in, d_in), (t_out, d_out) = edges
                    if 0.3 < t_out - t_in < 0.49:
                        yield sector, cycle, source, family, (t_in + t_out) / 2, t_out - t_in, d_in, d_out


def source_positions(archive):
    known = SkyCoord(79.65655716534 * u.deg, -58.05329639417 * u.deg)
    results = []
    for path in sorted(archive.glob("*382069441*_tp.fits")):
        for phase in (0.0, 0.5):
            period = 5.480803001454546
            row = localize(path, period, 3913.2235253139597 + phase * period, 0.3489853125)
            if row is None:
                raise ValueError(f"Insufficient events in {path.name}")
            position = SkyCoord(row["dip_ra"] * u.deg, row["dip_dec"] * u.deg)
            row["phase"] = phase
            row["distance_from_binary_arcsec"] = position.separation(known).arcsec
            results.append(row)
    if len(results) != 4:
        raise ValueError("Expected two primary and two secondary difference images")
    return results


def replay(archive, output):
    output.mkdir(parents=True, exist_ok=True)
    positions = source_positions(archive)
    (output / "source-positions.json").write_text(json.dumps(positions, indent=2) + "\n",
                                                  encoding="ascii")
    times = []
    edges = []
    for path in sorted(archive.glob("*382069435*-s_lc.fits")):
        args = read_light_curve(path)
        times.extend(trapezoid_records(*args))
        edges.extend(edge_records(*args))
    time_columns = "sector kind cycle flux midpoint midpoint_err_s half_width depth mad use".split()
    edge_columns = "sector cycle flux family midpoint edge_separation ingress_depth egress_depth".split()
    pd.DataFrame(times, columns=time_columns).to_csv(output / "trapezoid-times.csv", index=False)
    pd.DataFrame(edges, columns=edge_columns).to_csv(output / "edge-times.csv", index=False)
    gaia = pq.read_table(archive / "asas-gaia-catalog.parquet",
                         filters=[("source_id", "=", SOURCE)]).to_pandas()
    if len(gaia) != 1 or gaia["solution_type"].iat[0] != "Orbital":
        raise ValueError("Unexpected Gaia catalogue entries")
    gaia.to_csv(output / "gaia-orbit.csv", index=False)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=ROOT / "archive")
    parser.add_argument("--output", type=Path, default=ROOT / "replay")
    args = parser.parse_args()
    fetch_archive(args.archive)
    replay(args.archive, args.output)
