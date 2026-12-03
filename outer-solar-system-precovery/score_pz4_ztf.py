"""Stack ZTF difference-image photometry on the orbit fitted without the 2022 source."""
import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import re

from astropy.io import fits
from astropy.table import Table
from astropy.time import Time
from astropy.utils import iers
from astropy.wcs import WCS
import numpy as np

from fit_pz4_orbit import Dynamics, SCALES, digest, read_json
from score_pz4_fixed_track import image_amplitudes

ROOT = Path(__file__).resolve().parent
KEY = re.compile(r"ztf_(\d{14})_\d{6}_(z[gri])_c\d{2}_o_q[1-4]")


def summarize(values):
    vector = np.mean(values, axis=0)
    controls = vector[1:]
    median = np.median(controls)
    spread = 1.4826*np.median(np.abs(controls-median))
    return {
        "night_count": len(values), "target_night_mean": float(vector[0]),
        "controls_at_or_above_target": int(np.count_nonzero(controls >= vector[0])),
        "control_count": len(controls), "target_robust_z": float((vector[0]-median)/spread),
    }


def properties(path):
    with fits.open(path) as hdul:
        section = next(hdu for hdu in hdul if hdu.data is not None and hdu.data.ndim == 2)
        header = section.header
        return float(header["OBSJD"]), float(header["EXPTIME"]), float(header["SEEING"])


def main(args):
    iers.conf.auto_download = False
    files = sorted(path for path in args.cutouts.glob("*.fits") if KEY.fullmatch(path.stem))
    dates = []
    for path in files:
        jd, seconds, _ = properties(path)
        dates.append(Time(jd+seconds/172800, format="jd", scale="utc").isot)
    probes = [{"stn": "I41", "obstime": date} for date in dates]
    mpc_path = ROOT/"mpc-2023-PZ4.json"
    baseline_path = ROOT/"orbit-baseline-final.json"
    prior_path = ROOT/"archive-2019"/"gaia-plate-orbit-crosscheck.json"
    mpc = read_json(mpc_path)[0]["ADES_DF"]
    baseline = read_json(baseline_path)
    prior = read_json(prior_path)
    model = Dynamics(args.orbit_inputs, mpc, probes, False)
    if model.epoch != baseline["reference_epoch_tdb_jd"] or digest(model.ephem_path) != baseline["ephemeris_sha256"]:
        raise ValueError("Wrong orbit reference epoch or planetary ephemeris")
    times, observers = model.inputs(probes)
    state = np.array(prior["catalog_plus_three_2019"]["state"])
    orbit = np.rad2deg(model.predict(state/SCALES, times, observers))
    grid = np.array([(0, 0), *((x, y) for x in range(-30, 31, 5) for y in range(-30, 31, 5)
                              if 0 < np.hypot(x, y) <= 30)])
    nights = defaultdict(list)
    exposures, rejected = [], []
    for path, date, (ra, dec) in zip(files, dates, orbit):
        provenance = {"file": path.name, "sha256": digest(path)}
        with fits.open(path) as hdul:
            section = next(hdu for hdu in hdul if hdu.data is not None and hdu.data.ndim == 2)
            header = section.header
            fwhm = float(header["SEEING"])/float(header["PIXSCALE"])
            maglim = float(header["MAGLIM"])
            if not 1.2 <= fwhm <= 8:
                rejected.append({**provenance, "reason": "seeing outside 1.2–8 pixels"})
                continue
            coordinates = np.column_stack([ra+grid[:, 0]/(3600*np.cos(np.deg2rad(dec))),
                                           dec+grid[:, 1]/3600])
            flux = np.array(image_amplitudes(section.data, WCS(header).celestial, coordinates, fwhm), dtype=float)
        if not np.isfinite(flux).all():
            rejected.append({**provenance, "reason": "missing target or control pixels"})
            continue
        center = np.median(flux[1:])
        scale = 1.4826*np.median(np.abs(flux[1:]-center))
        if not scale > 0:
            rejected.append({**provenance, "reason": "zero control spread"})
            continue
        standardized = (flux-center)/scale
        band = KEY.fullmatch(path.stem)[2]
        nights[band, date[:10]].append(standardized)
        exposures.append({**provenance, "utc": date, "band": band,
                          "position_deg": [ra, dec], "score": float(standardized[0]), "header_maglim": maglim})
    means = {}
    summary = {}
    depths = {}
    for band in ("zg", "zr", "zi"):
        means[band] = {date: np.mean(scores, axis=0).tolist()
                       for (key, date), scores in sorted(nights.items()) if key == band}
        data = list(means[band].values())
        summary[band] = {name: summarize(subset) for name, subset in
                         (("all", data), ("odd_nights", data[::2]), ("even_nights", data[1::2])) if subset}
        # Ideal inverse-variance stack of the science-image limits, before subtraction noise.
        maglimits = np.array([row["header_maglim"] for row in exposures if row["band"] == band])
        if len(maglimits):
            depths[band] = {
                "median_single_image_maglim": float(np.median(maglimits)),
                "ideal_science_stack_maglim": float(23+1.25*np.log10(np.sum(10**(.8*(maglimits-23))))),
            }
    table = Table.read(args.archive, format="ascii.ipac")
    matches = {tuple(row[name] for name in ("filefracday", "field", "ccdid", "qid", "filtercode", "imgtypecode"))
               for row in table}
    output = {
        "date_range_utc": ["2022-06-01", "2022-11-30"],
        "most_count_by_filter": dict(Counter(fields[4] for fields in matches)),
        "most_september_15_count": sum(str(fields[0]).startswith("20220915") for fields in matches),
        "most_archive_sha256": digest(args.archive),
        "mpc_sha256": digest(mpc_path),
        "orbit_fit_sha256": digest(prior_path),
        "station_sha256": digest(args.orbit_inputs/"station-I41.json"),
        "downloaded_count": len(files),
        "exposures": exposures,
        "rejected": rejected,
        "target_and_control_offsets_arcsec": grid.tolist(),
        "night_scores": means,
        "summary": summary,
        "header_depth_benchmark": depths,
    }
    args.output.write_text(json.dumps(output, sort_keys=True, indent=2)+"\n", encoding="utf-8")
    print(len(files), len(exposures), len(rejected), summary)
    print("Science-image header depths", depths)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("archive", "cutouts", "orbit_inputs", "output"):
        parser.add_argument(name, type=Path)
    main(parser.parse_args())
