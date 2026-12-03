"""Independently measure the September image using a local plate fit and a stellar PSF."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

import numpy as np
from astropy.time import Time, TimeDelta
from astropy.io import fits
from scipy.ndimage import map_coordinates
from scipy.optimize import least_squares

from check_pz4_star_registration import peaks, read_image
from fit_pz4_orbit import SEPTEMBER_TIME


def fit_plate(data, wcs, ref, ref_wcs, center):
    x, y = np.round(center).astype(int)
    radius = 235
    start = np.maximum([x-radius,y-radius],0)
    tile = data[start[1]:y+radius+1,start[0]:x+radius+1]
    science = peaks(tile)+start
    legacy = peaks(ref)
    science = science[np.linalg.norm(science-center,axis=1)>18]
    if len(science)<8 or len(legacy)<8:
        raise ValueError("Too few source detections for plate matching")
    base = np.column_stack(wcs.world_to_pixel_values(*ref_wcs.pixel_to_world_values(*legacy.T)))
    distances = np.linalg.norm(science[:,None]-base,axis=-1)
    links = [(i,j) for i,j in enumerate(distances.argmin(axis=1))
             if distances[i,j]<2.0 and distances[:,j].argmin()==i]
    if len(links)<8:
        raise ValueError(f"Only {len(links)} sources matched to the reference")
    raw = np.array([science[i] for i,j in links])
    target = np.array([base[j] for i,j in links])
    reference_stars = np.array([legacy[j] for i,j in links])
    design = np.column_stack([np.ones(len(raw)),(raw-center)/200])
    keep = np.ones(len(raw),dtype=bool)
    for _ in range(4):
        if keep.sum()<8:
            raise ValueError("Fewer than eight reference sources")
        coef = np.linalg.lstsq(design[keep],(target-raw)[keep],rcond=None)[0]
        delta = target-raw-design@coef
        radial = np.linalg.norm(delta,axis=1)
        robust = 1.4826*np.median(np.abs(radial[keep]-np.median(radial[keep])))
        keep = radial <= max(0.45,3.5*robust)
    # Leave-one-out error is evaluated at the calibration stars, away from the candidate.
    design = design[keep]
    delta = (target-raw)[keep]
    beta = np.linalg.lstsq(design,delta,rcond=None)[0]
    leverage = np.einsum("ij,ji->i",design,np.linalg.pinv(design))
    loo = (delta-design@beta)/(1-leverage[:,None])
    return beta,raw[keep],reference_stars[keep],loo


def relative_stamp(image, location, radius):
    yy,xx = np.indices((2*radius+1,2*radius+1),dtype=float)-radius
    return map_coordinates(image,[yy+location[1],xx+location[0]],order=3,mode="nearest",prefilter=False)


def empirical_psf(data, stars):
    size = 9
    yy,xx = np.indices((2*size+1,2*size+1))-size
    rad = np.hypot(xx,yy)
    clean = []
    for pos in stars:
        stamp = relative_stamp(data,pos,size)
        stamp -= np.median(stamp[rad>=7])
        flux = stamp[rad<=5].sum()
        if flux>0 and stamp[size,size]>stamp.max()*0.75:
            clean.append(stamp/flux)
    if len(clean)<5:
        raise ValueError("Fewer than five stellar PSF templates")
    return np.median(clean,axis=0),len(clean)


def fit_candidate(data, psf, center):
    x0,y0 = np.round(center).astype(int)
    size = 6
    yy,xx = np.indices((2*size+1,2*size+1),dtype=float)-size
    chosen = np.hypot(xx,yy)<=size
    xx,yy = xx[chosen],yy[chosen]
    vals = data[(y0+yy).astype(int),(x0+xx).astype(int)]
    p0 = len(psf)//2
    init = center-[x0,y0]

    def model(dx,dy):
        template = map_coordinates(psf,[yy+p0-dy,xx+p0-dx],order=3)
        return np.column_stack([template,np.ones(len(xx))])

    def solve(design, counts):
        coeff = np.linalg.lstsq(design,counts,rcond=None)[0]
        return coeff, counts-design@coeff

    nearest_model = model(*init)
    forced = solve(nearest_model,vals)[0][0]
    peak = least_squares(lambda q:solve(model(*q),vals)[1],init,bounds=(init-3,init+3),
                         diff_step=1e-3)
    if (abs(peak.x-init) > 2.95).any():
        raise ValueError("Candidate fit hit the search boundary")
    profile = model(*peak.x)
    (flux,sky), residual = solve(profile,vals)
    sky_flux = []
    for oy in range(-65,66,13):
        for ox in range(-65,66,13):
            if np.hypot(ox,oy)<16:
                continue
            noise = data[(y0+oy+yy).astype(int),(x0+ox+xx).astype(int)]
            sky_flux.append(solve(nearest_model,noise)[0][0])
    median = np.median(sky_flux)
    sigma = 1.4826*np.median(np.abs(np.array(sky_flux)-median))
    noise_pixel = 1.4826*np.median(np.abs(residual-np.median(residual)))
    centroid_cov = noise_pixel**2*np.linalg.inv(peak.jac.T@peak.jac)
    return (peak.x+[x0,y0], float(flux), float(forced), float(sigma), float(median),
            centroid_cov, len(sky_flux))


def aperture(image, location, radius):
    stamp = relative_stamp(image,location,11)
    yy,xx = np.indices(stamp.shape)-11
    rad = np.hypot(xx,yy)
    return float(np.sum((stamp-np.median(stamp[rad>=8]))[rad<=radius]))


def static_limit(data, reference, stars, local_stars, candidate, ref_candidate):
    science_flux = np.array([aperture(data,xy,5) for xy in stars])
    reference_flux = np.array([aperture(reference,xy,5) for xy in local_stars])
    use = (science_flux>0)&(reference_flux>0)
    scale = np.median(reference_flux[use]/science_flux[use])
    flux = aperture(reference,ref_candidate,5)
    positions = [ref_candidate+[x,y] for x in range(-60,61,12) for y in range(-60,61,12)
                 if np.hypot(x,y)>15]
    blank = np.array([aperture(reference,xy,5) for xy in positions])
    sky = np.median(blank)
    robust = 1.4826*np.median(np.abs(blank-sky))
    science_equivalent = aperture(data,candidate,5)*scale
    return {"reference_snr": (flux-sky)/robust,
            "expected_reference_snr_for_stationary_source": science_equivalent/robust,
            "reference_calibrators": int(use.sum())}


def measure(args):
    orbit = json.loads(args.baseline.read_bytes())
    probe = orbit["catalog_only"]["archive_predictions"][0]
    if orbit.get("catalog_plus_september") or probe["obstime"] != SEPTEMBER_TIME+"Z":
        raise ValueError("Expected pre-fit September prediction from catalog-only orbit")
    data,wcs = read_image(args.science,"i")
    reference,ref_wcs = read_image(args.reference,"i")
    center = np.array(wcs.world_to_pixel_values(*probe["prediction_ra_dec_deg"]))
    correction,stars,ref_stars,loo = fit_plate(data,wcs,reference,ref_wcs,center)
    psf,n_psf = empirical_psf(data,stars)
    prediction_pixel = center-correction[0]
    xy,flux,forced,noise,background,ast_cov,blank_count = fit_candidate(data,psf,prediction_pixel)
    sky_xy = xy+np.r_[1,(xy-center)/200]@correction
    ra,dec = map(float,wcs.pixel_to_world_values(*sky_xy))
    ref_candidate = np.array(ref_wcs.world_to_pixel_values(ra,dec))
    static = static_limit(data,reference,stars,ref_stars,xy,ref_candidate)
    scale = np.sqrt(abs(np.linalg.det(wcs.pixel_scale_matrix)))*3600
    with fits.open(args.science) as hdus:
        header = hdus[0].header
        midpoint = Time(header["DATE-OBS"],format="isot",scale="utc")+TimeDelta(header["EXPTIME"]/2,format="sec")
        if abs((midpoint-Time(SEPTEMBER_TIME,format="isot",scale="utc")).sec) > 0.01:
            raise ValueError("Header and predicted observation midpoints differ")
    with fits.open(args.quality_mask) as hdus:
        dq = hdus[1]
        if dq.header["CCDNUM"] != 34 or dq.data.shape != data.shape:
            raise ValueError("The data-quality mask does not match the science detector")
        x,y = np.round(xy).astype(int)
        yy,xx = np.indices((13,13))-6
        quality = dq.data[y-6:y+7,x-6:x+7][np.hypot(xx,yy)<=5]
        flag_values,flag_counts = np.unique(quality,return_counts=True)
        flags = {str(int(k)):int(v) for k,v in zip(flag_values,flag_counts)}
    catalog_uncertainty = 0.2
    record = {"obstime":probe["obstime"],"stn":"W84","ra":ra,"dec":dec,
              "rmsra":catalog_uncertainty,"rmsdec":catalog_uncertainty,
              "image":"c4d_220915_043646_ooi_i_v1.fits.fz","fitted_snr":(flux-background)/noise,
              "forced_snr":(forced-background)/noise,
              "centroid_model_sigma_arcsec": (np.sqrt(np.linalg.eigvalsh(ast_cov))*scale).tolist(),
              "plate_reference_count":len(stars), "psf_star_count":n_psf,
              "plate_loo_rms_arcsec_per_coordinate":float(np.sqrt(np.mean(loo**2))*scale),
              "plate_shift_at_prediction_arcsec":float(np.linalg.norm(correction[0])*scale),
              "sky_positions":blank_count,"quality_mask_flags_in_five_pixel_radius":flags,
              "x_y_fits_one_based":(xy+1).tolist(), "midpoint_utc_from_header":midpoint.isot,
              "input_sha256":{label:sha256(path.read_bytes()).hexdigest() for label,path in
                              (("science",args.science),("reference",args.reference),("baseline",args.baseline),
                               ("quality_mask",args.quality_mask))},
              **static}
    args.output.write_text(json.dumps(record,sort_keys=True,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(record,sort_keys=True,indent=2),flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("science","reference","quality_mask","baseline","output"):
        cli.add_argument(name,type=Path)
    measure(cli.parse_args())
