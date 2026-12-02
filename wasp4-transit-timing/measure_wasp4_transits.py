"""Measure WASP-4 b transits and hold the 2026 TESS sectors out of clock fits."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from astropy.io import fits
import numpy as np
from scipy.optimize import least_squares

TIC = 402026209
BJD_REF = 2457000
REFERENCE = 1355.18448
PERIOD = 1.33823147
TRAINING_SECTORS = {2, 28, 29, 69, 96}
NEW_SECTORS = {103, 105, 106}
DURATION = .07814
INGRESS = .0135
SECONDS = 86400


def fit_one(x, y, err, shape_duration):
    duration = shape_duration
    samples = (np.arange(7) - 3) * (120 / SECONDS / 7)

    def residual(p):
        delta, depth, level, gradient = p
        separation = abs(x[:, None] + samples - delta)
        shape = np.clip((duration/2-separation)/INGRESS, 0, 1).mean(axis=1)
        return (y - level - gradient*x + depth*shape)/err

    fit = least_squares(residual, [0, .023, 1, 0],
                        bounds=([-.025, .008, .96,-.35],[.025,.05,1.04,.35]))
    delta = fit.x[0]
    if not fit.success or abs(delta) > .0245:
        return None
    variance = max(1.0, float(np.sum(fit.fun**2)/(len(y)-4)))
    formal = np.sqrt(np.linalg.inv(fit.jac.T @ fit.jac)[0, 0] * variance)
    return float(delta), float(formal)


def read_transits(path, entry):
    if sha256(path.read_bytes()).hexdigest() != entry["sha256"]:
        raise ValueError(f"Input hash mismatch: {path.name}")
    with fits.open(path) as h:
        hdr = h[1].header
        if (h[0].header["TICID"] != TIC or h[0].header["SECTOR"] != entry["sector"]
                or hdr["TIMESYS"] != "TDB" or hdr["BJDREFI"] != BJD_REF
                or float(hdr["BJDREFF"]) != 0):
            raise ValueError(f"Unexpected target, sector or time system in {path.name}")
        data = h[1].data
        keep = np.isfinite(data["TIME"]) & (data["QUALITY"] == 0)
        for col in ("SAP_FLUX", "SAP_FLUX_ERR", "PDCSAP_FLUX", "PDCSAP_FLUX_ERR"):
            keep &= np.isfinite(data[col]) & (data[col] > 0)
        t = data["TIME"][keep]
        fluxes = {key: (data[key+"_FLUX"][keep],data[key+"_FLUX_ERR"][keep])
                  for key in ("SAP","PDCSAP")}
    output = []
    for epoch in range(int((t.min()-REFERENCE)/PERIOD)-1,int((t.max()-REFERENCE)/PERIOD)+2):
        forecast = REFERENCE + epoch*PERIOD
        indices = abs(t-forecast) <= .12
        rel = t[indices]-forecast
        if min((rel < -.056).sum(),(rel > .056).sum()) < 20 or (abs(rel)<.045).sum()<45:
            continue
        near = rel[abs(rel)<.056]
        if np.diff(near).max() > .013:
            continue
        estimated = {}
        for key, (flux,err) in fluxes.items():
            norm = np.median(flux[indices][abs(rel)>.055])
            estimated[key] = fit_one(rel,flux[indices]/norm,err[indices]/norm,DURATION)
        pd = estimated["PDCSAP"]
        sap = estimated["SAP"]
        if pd is None or sap is None:
            continue
        f, err = fluxes["PDCSAP"]
        norm = np.median(f[indices][abs(rel)>.055])
        alternate = fit_one(rel,f[indices]/norm,err[indices]/norm,.083)
        if alternate is None:
            continue
        output.append({"sector":entry["sector"], "epoch":epoch,"points":len(rel),
                       "btjd_tdb":float(forecast+pd[0]), "formal_error_seconds":pd[1]*SECONDS,
                       "sap_minus_corrected_seconds":(sap[0]-pd[0])*SECONDS,
                       "alternate_duration_minus_nominal_seconds":(alternate[0]-pd[0])*SECONDS})
    return output


def fits_prior(early, late):
    epoch=np.array([r["epoch"] for r in early])
    center=float(np.mean(epoch))
    values=np.array([r["btjd_tdb"]-REFERENCE-r["epoch"]*PERIOD for r in early])*SECONDS
    errors=np.maximum(20,np.array([r["formal_error_seconds"] for r in early]))
    new_epoch=np.array([r["epoch"] for r in late])
    new=np.array([r["btjd_tdb"]-REFERENCE-r["epoch"]*PERIOD for r in late])*SECONDS
    answer={}
    for degree in (1,2):
        design = np.vander((epoch-center)/1000,degree+1)
        coef=np.linalg.lstsq(design/errors[:,None],values/errors,rcond=None)[0]
        pred=np.polyval(coef,(new_epoch-center)/1000)
        missing=new-pred
        sector = np.array([row["sector"] for row in late])
        answer["constant" if degree==1 else "quadratic"] = {
            "training_rms_seconds":float(np.sqrt(np.mean((values-design@coef)**2))),
            "heldout_rms_seconds":float(np.sqrt(np.mean(missing**2))),
            "heldout_sector_median_residual_seconds":{str(num):float(np.median(missing[sector==num]))
                                                       for num in sorted(NEW_SECTORS)},
            "center_epoch":center, "coefficients_seconds_per_scaled_epoch":coef.tolist(),
        }
    return answer


def main(root, output, metadata):
    manifest = json.loads((metadata/"fits-manifest.json").read_bytes())
    sectors = TRAINING_SECTORS | NEW_SECTORS
    if len(manifest) != len(sectors) or {row["sector"] for row in manifest} != sectors:
        raise ValueError("Unexpected sector manifest")
    timings = sorted([row for entry in manifest for row in read_transits(root/entry["file"],entry)],
                     key=lambda row:row["epoch"])
    early = [row for row in timings if row["sector"] in TRAINING_SECTORS]
    late = [row for row in timings if row["sector"] in NEW_SECTORS]
    if {r["sector"] for r in late}!=NEW_SECTORS or len(early)<30:
        raise ValueError("Insufficient coverage for the holdout")
    print("Transits per sector", {key:sum(r["sector"]==key for r in timings)
                                 for key in sorted({r["sector"] for r in timings})})
    result={"inputs":manifest, "time_standard":"BJD_TDB minus 2457000",
            "reference_btjd":REFERENCE, "reference_period_days":PERIOD,
            "heldout_sectors":sorted(NEW_SECTORS), "prior_fits":fits_prior(early,late), "timings":timings}
    print(result["prior_fits"])
    print("median absolute SAP-vs-PDCSAP seconds",np.median([abs(row["sap_minus_corrected_seconds"]) for row in late]))
    print("median absolute shape sensitivity seconds",
          np.median([abs(row["alternate_duration_minus_nominal_seconds"]) for row in late]))
    output.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n",encoding="utf-8")


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("root",type=Path)
    cli.add_argument("output",type=Path)
    cli.add_argument("--metadata",type=Path,default=Path(__file__).resolve().parent)
    a=cli.parse_args()
    main(a.root,a.output,a.metadata)
