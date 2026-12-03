"""Check the earlier DECam candidate centroids, Pan-STARRS reference, and quality masks."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from astropy.io import fits
from astropy.time import Time, TimeDelta
import numpy as np

from check_pz4_star_registration import read_image
from measure_pz4_sources import point_source,load_stamp
from remeasure_pz4_precovery import empirical_psf,fit_candidate,fit_plate


def read(path):
    return json.loads(path.read_bytes())


def validated(root, product):
    path=root/product["file"]
    if sha256(path.read_bytes()).hexdigest()!=product["sha256"]:
        raise ValueError(f"Provenance differs in {path.name}")
    return path


def measure(root, row, validation, screen):
    ra,dec=screen["prediction_ra_dec_deg"]
    east,north=screen["peak"]["east_north_arcsec"]
    band=row["filter"]
    science=validated(root,row)
    static=validated(root,validation["ps1"])
    mask=validated(root,validation["mask"])
    image,wcs=read_image(science,band)
    reference,rwcs=read_image(static,band)
    nominal=np.array(wcs.world_to_pixel_values(ra,dec))
    correction,stars,_,loo=fit_plate(image,wcs,reference,rwcs,nominal)
    psf,n_psf=empirical_psf(image,stars)
    peak_ra=ra+east/(3600*np.cos(np.deg2rad(dec)))
    peak_dec=dec+north/3600
    center=np.array(wcs.world_to_pixel_values(peak_ra,peak_dec))-correction[0]
    xy,flux,forced,noise,sky,pcov,_=fit_candidate(image,psf,center)
    calibrated=xy+np.r_[1,(xy-nominal)/200]@correction
    out_ra,out_dec=map(float,wcs.pixel_to_world_values(*calibrated))
    ref_stamp,_,x,y=load_stamp(static,out_ra,out_dec,band)
    reference_score=point_source(ref_stamp,x,y,4.8)["nominal_snr"]
    scale=np.sqrt(abs(np.linalg.det(wcs.pixel_scale_matrix)))*3600
    with fits.open(mask) as m:
        nx,ny=np.round(xy).astype(int)
        if m[1].header["CCDNUM"]!=row["detector"]["ccd"]:
            raise ValueError("Unexpected quality detector")
        yy,xx=np.indices((11,11))-5
        flags=m[1].data[ny-5:ny+6,nx-5:nx+6][np.hypot(xx,yy)<=5]
    with fits.open(science) as f:
        mid=Time(f[0].header["DATE-OBS"],scale="utc")+TimeDelta(f[0].header["EXPTIME"]/2,format="sec")
        header_delta=(mid-Time(row["mjd_at_midpoint"],format="mjd",scale="utc")).sec
        if abs(header_delta)>1:
            raise ValueError("Catalog time differs from the FITS header midpoint")
    values,counts=np.unique(flags,return_counts=True)
    return {"image":row["image"],"stn":"W84","obstime":mid.isot+"Z","ra":out_ra,"dec":out_dec,
            "rmsra":.30,"rmsdec":.30,"fitted_snr":float((flux-sky)/noise),
            "fixed_at_screen_peak_snr":float((forced-sky)/noise),"static_reference_fixed_score":reference_score,
            "stars_on_plate":len(stars),"psf_stars":n_psf,"astrometric_rms_arcsec":float(np.sqrt(np.mean(loo**2))*scale),
            "centroid_sigma_arcsec":(np.sqrt(np.linalg.eigvalsh(pcov))*scale).tolist(),
            "quality_flags":dict(zip(map(lambda v:str(int(v)),values),map(int,counts))),
            "catalog_minus_header_time_sec":float(-header_delta),
            "science_sha256":row["sha256"],"static_sha256":validation["ps1"]["sha256"],
            "mask_sha256":validation["mask"]["sha256"]}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("root",type=Path)
    a=p.parse_args()
    root=a.root
    projected={r["image"]:r for r in read(root/"decam-2019-screen.json")["images"]}
    aux={r["image"]:r for r in read(root/"decam-2019-validation-manifest.json")}
    result=[]
    for row in read(root/"decam-2019-manifest.json"):
        if row["image"] not in projected:
            continue
        try:
            record=measure(root,row,aux[row["image"]],projected[row["image"]])
        except (ValueError,KeyError) as exc:
            print(row["image"],exc,flush=True)
            continue
        print(record,flush=True)
        result.append(record)
    (root/"decam-2019-candidate-astrometry.json").write_text(json.dumps(result,indent=2,sort_keys=True)+"\n",encoding="utf-8")
