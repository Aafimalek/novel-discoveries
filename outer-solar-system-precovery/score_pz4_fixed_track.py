"""Measure the catalog-only trajectory and identically shifted controls in each DECam image."""
import argparse
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path

from astropy.time import Time
from astropy.utils import iers
import numpy as np

from check_pz4_star_registration import read_image
from fit_pz4_orbit import Dynamics, SCALES


def offsets():
    grid = np.arange(-10, 10.1, 2)
    return [(0., 0.), *((dx, dy) for dx in grid for dy in grid if 0 < np.hypot(dx, dy) <= 10)]


def forced_amplitudes(path, coordinates, band, fwhm):
    image, wcs = read_image(path, band)
    return image_amplitudes(image, wcs, coordinates, fwhm)


def image_amplitudes(image, wcs, coordinates, fwhm):
    ra, dec = coordinates.T
    xc, yc = wcs.world_to_pixel_values(ra, dec)
    sigma = fwhm/2.35482
    radius = int(np.ceil(3*sigma))
    yy, xx = np.indices((2*radius+1, 2*radius+1)) - radius
    output = []
    for x,y in zip(xc,yc):
        ix,iy = int(round(x)),int(round(y))
        if min(ix,iy,image.shape[1]-1-ix,image.shape[0]-1-iy) < radius:
            output.append(None)
            continue
        stamp = image[iy-radius:iy+radius+1,ix-radius:ix+radius+1]
        psf = np.exp(-((xx+ix-x)**2+(yy+iy-y)**2)/(2*sigma**2))
        keep = np.hypot(xx+ix-x,yy+iy-y)<=radius
        keep &= np.isfinite(stamp)
        if keep.sum() < 25:
            output.append(None)
            continue
        design = np.column_stack([psf[keep], np.ones(keep.sum())])
        amplitude, _ = np.linalg.lstsq(design,stamp[keep],rcond=None)[0]
        output.append(float(amplitude))
    return output


def record_score(names, vector):
    controls = vector[1:]
    return {"epoch_count":len(names),"epochs":names,"target_score":float(vector[0]),
            "controls_at_or_above_target":int(np.sum(controls>=vector[0])),
            "control_count":len(controls),
            "control_median":float(np.median(controls)),
            "control_max":float(np.max(controls))}


def main(a):
    iers.conf.auto_download = False
    catalog = json.loads(a.catalog.read_bytes())[0]["ADES_DF"]
    base = json.loads(a.baseline.read_bytes())
    if base.get("catalog_plus_september") or base["mpc_observations_sha256"] != sha256(a.catalog.read_bytes()).hexdigest():
        raise ValueError("Expected the independent catalog-only fit for these observations")
    images = json.loads(a.screen.read_bytes())["pz4"]["screens"]
    dates = Time([item["archive_mjd"] for item in images], format="mjd",scale="utc")
    probes = [{"stn":"W84","obstime":time.isot+"Z"} for time in dates]
    model = Dynamics(a.orbit_inputs,catalog,probes,False)
    if model.epoch != base["reference_epoch_tdb_jd"] or sha256(model.ephem_path.read_bytes()).hexdigest() != base["ephemeris_sha256"]:
        raise ValueError("Incorrect orbit reference epoch or ephemeris")
    times, observers = model.inputs(probes)
    track = np.rad2deg(model.predict(np.asarray(base["catalog_only"]["state"])/SCALES,times,observers))
    grid = np.asarray(offsets())
    amplitudes = []
    for row, (ra, dec) in zip(images, track):
        ra_scale = 3600*np.cos(np.deg2rad(dec))
        coordinates = np.column_stack([ra + grid[:,0]/ra_scale,dec + grid[:,1]/3600])
        science = a.images / row["source_file"]
        actual_hash = sha256(science.read_bytes()).hexdigest()
        if actual_hash != row["sha256"]:
            raise ValueError(f"Science image provenance differs for {science.name}")
        amplitudes.append(forced_amplitudes(science,coordinates,row["archive_filter"],float(row["header"]["FWHM"])))
    raw = np.array(amplitudes,dtype=float)
    shared = np.isfinite(raw).all(axis=0)
    if not shared[0] or shared.sum() < 40:
        raise ValueError("Insufficient common control coverage")
    raw = raw[:,shared]
    center = np.median(raw[:,1:],axis=1,keepdims=True)
    scale = 1.4826*np.median(abs(raw[:,1:]-center),axis=1,keepdims=True)
    if np.any(scale <= 0):
        raise ValueError("Invalid control flux spread")
    scores = (raw-center)/scale
    by_night = defaultdict(list)
    exposures = []
    for row, probe, position, score in zip(images,probes,track,scores):
        night = probe["obstime"][:10]
        by_night[night].append(score)
        exposures.append({"image":row["image_name"],"obstime":probe["obstime"],
                          "fixed_ra_dec_deg":position.tolist(),"target_score":float(score[0]),
                          "controls_at_or_above_target":int(np.sum(score[1:]>=score[0]))})
    night_scores = {day:np.mean(values,axis=0) for day,values in by_night.items()}
    september = [day for day in night_scores if day.startswith("2022")]
    later = [day for day in night_scores if day.startswith("2023")]
    scenarios = {"september_only":september,"later_nights":later,"all_nights":[*september,*later]}
    data = {"band_and_seeing_from_fits":True,"common_sky_offsets_east_north_arcsec":grid[shared].tolist(),
            "exposures":exposures,"combined":{},"night_scores":{day:values.tolist() for day,values in night_scores.items()},
            "catalog_only_fit_sha256":sha256(a.baseline.read_bytes()).hexdigest(),
            "screen_sha256":sha256(a.screen.read_bytes()).hexdigest(),
            "image_sha256":{row["image_name"]:row["sha256"] for row in images}}
    for key,days in scenarios.items():
        result = record_score(days,np.mean([night_scores[n] for n in days],axis=0))
        data["combined"][key] = result
        print(key,result,flush=True)
    a.output.write_text(json.dumps(data,indent=2,sort_keys=True)+"\n",encoding="utf-8")


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    for arg in ("catalog","baseline","orbit_inputs","screen","images","output"):
        cli.add_argument(arg,type=Path)
    main(cli.parse_args())
