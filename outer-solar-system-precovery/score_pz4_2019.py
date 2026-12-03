"""Search earlier DECam images after centering on a fit to cataloged astrometry only."""
import argparse
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
import warnings

from astropy.io import fits
from astropy.time import Time
from astropy.utils import iers
from astropy.wcs import WCS
import numpy as np
from scipy.ndimage import gaussian_filter, map_coordinates

from fit_pz4_orbit import Dynamics, fit, forecast, read_json


def map_detector(path, ra, dec, offsets):
    with fits.open(path) as hdus, warnings.catch_warnings():
        warnings.simplefilter("ignore")
        detector=hdus[1]
        wcs=WCS(detector.header).celestial
        fwhm=detector.header.get("FWHM") or hdus[0].header["FWHM"]
        nx=detector.data.shape[1]
        ny=detector.data.shape[0]
        xs,ys=wcs.world_to_pixel_values(ra+offsets[0]/(3600*np.cos(np.deg2rad(dec))),
                                       dec+offsets[1]/3600)
        left=max(0,int(np.floor(xs.min()))-23)
        right=min(nx,int(np.ceil(xs.max()))+24)
        bottom=max(0,int(np.floor(ys.min()))-23)
        top=min(ny,int(np.ceil(ys.max()))+24)
        pixels=np.asarray(detector.data[bottom:top,left:right],dtype=float)
    if pixels.size==0:
        raise ValueError(f"Prediction misses the detector in {path.name}")
    finite=np.isfinite(pixels)
    pixels=np.where(finite,pixels,np.median(pixels[finite]))
    psf=gaussian_filter(pixels,float(fwhm)/2.35482)-gaussian_filter(pixels,max(6,float(fwhm)*2))
    valid=(xs>left+8)&(xs<right-8)&(ys>bottom+8)&(ys<top-8)
    raster=map_coordinates(psf,[ys-bottom,xs-left],order=1,mode="nearest")
    outside=(np.hypot(*offsets)>20)&valid
    background=np.median(raster[outside])
    noise=1.4826*np.median(abs(raster[outside]-background))
    return np.where(valid,(raster-background)/noise,np.nan),float(fwhm)


def peak(raster, offsets, search):
    scores=np.where(search & np.isfinite(raster),raster,-np.inf)
    y,x=np.unravel_index(scores.argmax(),scores.shape)
    return {"score":float(scores[y,x]),
            "east_north_arcsec":[float(offsets[0][y,x]),float(offsets[1][y,x])]}


def main(a):
    iers.conf.auto_download=False
    entries=[r for r in read_json(a.manifest) if "file" in r]
    catalog=read_json(a.catalog)[0]["ADES_DF"]
    times=Time([r["mjd_at_midpoint"] for r in entries],format="mjd",scale="utc")
    probes=[{"stn":"W84","obstime":t.isot+"Z"} for t in times]
    model=Dynamics(a.orbit_inputs,catalog,probes,False)
    base,state,cov=fit(model,catalog,model.seed(catalog,40),.15,.05)
    forecasts=forecast(model,probes,state,cov)
    grid=np.arange(-32.,32.01,.4)
    offsets=np.meshgrid(grid,grid)
    at_center=(len(grid)//2,len(grid)//2)
    nights=defaultdict(list)
    report=[]
    search_masks=[]
    for r,f in zip(entries,forecasts):
        path=a.images/r["file"]
        actual=sha256(path.read_bytes()).hexdigest()
        if actual != r["sha256"]:
            raise ValueError(f"Unexpected image content for {path.name}")
        raster,fwhm=map_detector(path,*f["prediction_ra_dec_deg"],offsets)
        inv=np.linalg.inv(f["sky_covariance_arcsec2"])
        shifts=np.stack(offsets,axis=-1)
        search=np.einsum("...i,ij,...j->...",shifts,inv,shifts)<=9
        search_masks.append(search)
        payload={**f,"image":r["image"],"filter":r["filter"],"fwhm_pixels":fwhm,
                 "center_score":float(raster[at_center]),"peak":peak(raster,offsets,search)}
        report.append(payload)
        night=f["obstime"][:10]
        nights[night].append(raster)
        print(r["image"],f["principal_sigma_arcsec"],payload["center_score"],payload["peak"],flush=True)
    by_night={k:np.mean(v,axis=0) for k,v in nights.items()}
    june=[v for k,v in by_night.items() if k.startswith("2019-06")]
    both=np.mean(june,axis=0) if len(june)==2 else None
    combined={}
    for key,raster in [*by_night.items(),("both_june_nights",both)]:
        if raster is None:
            continue
        selected=[m for r,m in zip(report,search_masks) if r["obstime"].startswith(key) or
                  (key=="both_june_nights" and r["obstime"].startswith("2019-06"))]
        search=np.logical_and.reduce(selected)
        p=peak(raster,offsets,search)
        yl,xl=[int(round((p["east_north_arcsec"][i]+32)/.4)) for i in (1,0)]
        epoch_values=[float(v[yl,xl]) for k,v in by_night.items() if k==key or
                      (key=="both_june_nights" and k.startswith("2019-06"))]
        combined[key]={"peak":p,"center_score":float(raster[at_center]),
                       "individual_night_scores_at_peak":epoch_values}
        print(key,combined[key],flush=True)
    output={"source_manifest_sha256":sha256(a.manifest.read_bytes()).hexdigest(),
            "catalog_only_fit_rms_arcsec":base["rms_arcsec_per_coordinate"],
            "images":report,"night_results":combined}
    a.output.write_text(json.dumps(output,indent=2,sort_keys=True)+"\n",encoding="utf-8")
    if a.maps:
        np.savez_compressed(a.maps,grid=grid,**{k:v for k,v in by_night.items()})


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("catalog","orbit_inputs","manifest","images","output"):
        p.add_argument(name,type=Path)
    p.add_argument("--maps",type=Path)
    main(p.parse_args())
