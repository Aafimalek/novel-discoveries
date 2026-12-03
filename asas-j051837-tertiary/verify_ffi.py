"""Score two extra sectors from full-frame image cutouts without refitting the orbit."""
import argparse
import csv
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile

from astropy.constants import c
from astropy.coordinates import SkyCoord, get_body_barycentric
from astropy.io import fits
from astropy.time import Time
from astropy import units as u
from astropy.wcs import WCS
import numpy as np
import pandas as pd
import requests

from replay import EDGE_EPOCH, EDGE_PERIOD, trapezoid
from verify import ROOT, gaia_shape, season_test, sector_times, tcb_from_btjd

COORDINATE = SkyCoord(79.65655716534 * u.deg, -58.05329639417 * u.deg)
COLUMNS = "sector radius cycle midpoint formal_s half_width depth mad delay linear_prediction gaia_prediction".split()


def acquire_cutout(row, cache):
    cache.mkdir(parents=True, exist_ok=True)
    path = cache / row["filename"]
    if not path.exists():
        response = requests.get(row["url"], timeout=(15, 120))
        response.raise_for_status()
        with ZipFile(BytesIO(response.content)) as bundle:
            images = [name for name in bundle.namelist() if name.endswith(".fits")]
            if len(images) != 1:
                raise ValueError(f"Expected a single image series for sector {row['sector']}")
            path.write_bytes(bundle.read(images[0]))
    return path


def light_curve(path):
    with fits.open(path) as hdul:
        sector = hdul[0].header["SECTOR"]
        tab = hdul[1].data
        fingerprint = sha256()
        for name in ("TIME", "TIMECORR", "FLUX", "QUALITY"):
            fingerprint.update(tab[name].astype(">f8").tobytes())
        digest = fingerprint.hexdigest()
        time = np.array(tab["TIME"], float)
        correction = np.array(tab["TIMECORR"], float)
        valid = np.isfinite(time + correction) & (tab["QUALITY"] == 0)
        uncorrected = time[valid] - correction[valid]
        spacecraft_time = Time(2457000, uncorrected, format="jd", scale="tdb")
        earth = get_body_barycentric("earth", spacecraft_time)
        ray = COORDINATE.cartesian.xyz.value
        delay = (np.sum(earth.xyz * ray[:, None], axis=0) / c).to_value(u.d)
        target_time = uncorrected + delay
        flux = np.array(tab["FLUX"][valid], float)
        center = WCS(hdul[2].header).world_to_pixel(COORDINATE)
    return sector, digest, target_time, flux, center


def time_primary_eclipses(sector, time, image, center):
    yy, xx = np.indices(image.shape[1:])
    r = np.hypot(xx - center[0], yy - center[1])
    median = np.median(image, axis=0)
    first = int(np.ceil((time[0] - EDGE_EPOCH) / EDGE_PERIOD))
    last = int(np.floor((time[-1] - EDGE_EPOCH) / EDGE_PERIOD))
    for radius in (1.35, 1.8, 2.25):
        mask = (r < radius) & (median > 5)
        if mask.sum() < 3:
            continue
        flux = image[:, mask].sum(axis=1)
        flux /= np.median(flux)
        for cycle in range(first, last + 1):
            prediction = EDGE_EPOCH + cycle * EDGE_PERIOD
            local = abs(time - prediction) < 0.48
            x = time[local] - prediction
            if len(x) < 125 or min(np.sum(x < -0.25), np.sum(x > 0.25)) < 24:
                continue
            center_delay, error, width, depth, mad, use = trapezoid(x, flux[local], 0, 2)
            if use and 0.185 < width < 0.26:
                yield sector, radius, cycle, prediction + center_delay, error, width, depth, mad


def predictions(orbit, fits, cycles, midpoints):
    x = (cycles - 220) / 200
    linear = fits["linear"][0] + fits["linear"][1] * x
    gaia = (fits["gaia"][0] + fits["gaia"][1] * x
            + fits["gaia"][2] * gaia_shape(tcb_from_btjd(midpoints), orbit))
    return linear, gaia


def check(path, output, download):
    data = ROOT / "data"
    baseline = pd.read_csv(data / "ffi-holdout-times.csv")
    timing = pd.read_csv(data / "trapezoid-times.csv")
    training = sector_times(timing[(timing.kind == 0) & timing.use & (timing.flux == "sap")])
    orbit = pd.read_csv(data / "gaia-orbit.csv").iloc[0]
    _, fits = season_test(training, orbit)
    if download:
        with (data / "ffi-archive-products.csv").open() as stream:
            manifest = list(csv.DictReader(stream))
        records = []
        for row in manifest:
            sector, digest, time, image, center = light_curve(acquire_cutout(row, path))
            if sector != int(row["sector"]) or digest != row["science_sha256"]:
                raise ValueError(f"Archive science data differ for sector {sector}")
            np.testing.assert_allclose(center, [float(row["x"]), float(row["y"])], atol=1e-6)
            records.extend(time_primary_eclipses(sector, time, image, center))
        table = pd.DataFrame(records, columns=COLUMNS[:8])
        table["delay"] = (table.midpoint - EDGE_EPOCH - EDGE_PERIOD * table.cycle) * 86400
    else:
        table = baseline[COLUMNS[:9]].copy()
    linear, gaia = predictions(orbit, fits, table.cycle.to_numpy(), table.midpoint.to_numpy())
    table["linear_prediction"] = linear
    table["gaia_prediction"] = gaia
    keys = ["sector", "radius", "cycle"]
    table = table.sort_values(keys).reset_index(drop=True)
    baseline = baseline.sort_values(keys).reset_index(drop=True)
    assert table[keys].equals(baseline[keys])
    for column in ("delay", "linear_prediction", "gaia_prediction"):
        np.testing.assert_allclose(table[column], baseline[column], atol=0.5, rtol=0)
    summary = []
    for (sector, radius), group in table.groupby(["sector", "radius"]):
        err_null = float(np.median(abs(group.delay - group.linear_prediction)))
        err_gaia = float(np.median(abs(group.delay - group.gaia_prediction)))
        assert err_gaia < err_null
        summary.append((sector, radius, len(group), err_null, err_gaia))
        if radius == 1.35:
            print(f"Sector {sector}: {len(group)} held-out eclipses, "
                  f"median absolute error {err_null:.1f} s constant period, {err_gaia:.1f} s Gaia orbit")
    output.mkdir(parents=True, exist_ok=True)
    table.to_csv(output / "ffi-holdout-times.csv", index=False)
    pd.DataFrame(summary, columns=["sector", "radius", "eclipses", "constant_median_abs_s",
                                  "gaia_median_abs_s"]).to_csv(output / "ffi-scores.csv", index=False)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=ROOT / "archive")
    parser.add_argument("--output", type=Path, default=ROOT / "replay")
    parser.add_argument("--download", action="store_true")
    options = parser.parse_args()
    check(options.archive, options.output, options.download)
