"""Independent limb-darkened fits and frozen forecasts for WASP-4 b."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

from astropy.io import fits
import batman
import numpy as np
from scipy.optimize import least_squares

TIC = 402026209
SECONDS = 86400
HISTORICAL = {2, 28, 29, 69, 96}
TEST = {103, 105, 106}
REFERENCE = 1355.18448
PERIOD = 1.33823147
WINDOW = .12
OCCULTATION_MARGIN = .055
DEFAULT_LIMB = (.38,.22)
CONTROL = [
    2460909.86707,2460911.20587,2460912.54389,2460913.88185,2460915.22090,
    2460916.55882,2460917.89716,2460919.23551,2460923.24982,2460924.58793,
    2460925.92689,2460928.60266,2460929.94090,2460931.27952,2460932.61711,
]


def read_file(root, entry, cadence):
    source = root / entry["file"]
    if sha256(source.read_bytes()).hexdigest() != entry["sha256"]:
        raise ValueError(f"Unexpected data hash: {source.name}")
    with fits.open(source) as hdus:
        header = hdus[1].header
        if (hdus[0].header["TICID"] != TIC or hdus[0].header["SECTOR"] != entry["sector"]
                or header["TIMESYS"] != "TDB" or header["BJDREFI"] != 2457000
                or header["BJDREFF"] != 0 or abs(header["TIMEDEL"]*SECONDS-cadence) > .05):
            raise ValueError(f"Unexpected time-system or data identity: {source.name}")
        record = hdus[1].data
        valid = (record["QUALITY"] == 0) & np.isfinite(record["TIME"])
        for key in ("PDCSAP_FLUX","PDCSAP_FLUX_ERR"):
            valid &= np.isfinite(record[key]) & (record[key]>0)
        t, f, error = (np.array(record[key][valid],float)
                       for key in ("TIME","PDCSAP_FLUX","PDCSAP_FLUX_ERR"))
    result={}
    for epoch in range(int((t.min()-REFERENCE)/PERIOD)-1,int((t.max()-REFERENCE)/PERIOD)+2):
        expected=REFERENCE+epoch*PERIOD
        select=abs(t-expected)<=WINDOW
        x=t[select]-expected
        points=120/cadence
        if (min((x<-.056).sum(),(x>.056).sum())<20*points or (abs(x)<.045).sum()<45*points
                or np.diff(x[abs(x)<.056]).max()>.013):
            continue
        outside=abs(x)>OCCULTATION_MARGIN
        baseline=np.polyval(np.polyfit(x[outside],f[select][outside],1),x)
        result[epoch]=(x,f[select]/baseline,error[select]/baseline)
    return result


def params(g, limb):
    radius,a,b=g
    p=batman.TransitParams()
    p.t0=0
    p.per=PERIOD
    p.rp=radius
    p.a=a
    p.inc=np.degrees(np.arccos(b/a))
    p.ecc=0
    p.w=90
    p.u=list(limb)
    p.limb_dark="quadratic"
    return p


def shape(geometry, limb, cadence, grid, center):
    p=params(geometry,limb)
    return batman.TransitModel(p,grid-center,supersample_factor=9,exp_time=cadence/SECONDS).light_curve(p)


def fit_shared_geometry(old, centers, limb):
    points=[]; flux=[]; noise=[]
    for key, obs in old.items():
        if key not in centers:
            continue
        t,f,e=obs
        points.extend(t-centers[key]); flux.extend(f); noise.extend(e)
    t,y,e=(np.asarray(x,float) for x in (points,flux,noise))
    model=batman.TransitModel(params([.15,5.5,.25],limb),t,supersample_factor=9,exp_time=120/SECONDS)
    opt=least_squares(lambda v:(y-model.light_curve(params(v,limb)))/e,
                      [.15,5.5,.25],bounds=([.12,4.,.001],[.18,7.,.83]),loss="soft_l1")
    if not opt.success:
        raise RuntimeError(opt.message)
    return opt.x.tolist()


def measure(obs, templates):
    x,y,e=obs
    grid, model=templates
    def residual(v):
        shift,depth,level,slope=v
        flux=np.interp(x-shift,grid,model)-1
        return (y-level-slope*x-depth*flux)/e
    opt=least_squares(residual,[0,1,1,0],bounds=([-.022,.5,.96,-.25],[.022,1.5,1.04,.25]),loss="soft_l1")
    if not opt.success or abs(opt.x[0])>.021:
        raise RuntimeError("Failed timing fit")
    scatter=max(1,float(np.sum(opt.fun**2)/(len(x)-4)))
    precision=float(np.sqrt(np.linalg.inv(opt.jac.T@opt.jac)[0,0]*scatter)*SECONDS)
    return opt.x[0],precision


def trend_models(rows, cadence):
    reference=[r for r in rows if r["sector"] in HISTORICAL and r["cadence"]==120]
    followup=[r for r in rows if r["sector"] in TEST and r["cadence"]==cadence]
    x=np.array([row["epoch"] for row in reference]); center=x.mean()
    t=np.array([row["epoch"] for row in followup])
    values=np.array([row["btjd"]-REFERENCE-row["epoch"]*PERIOD for row in reference])*SECONDS
    out=np.array([row["btjd"]-REFERENCE-row["epoch"]*PERIOD for row in followup])*SECONDS
    weights=np.maximum(25,np.array([row["formal_seconds"] for row in reference]))
    result={}
    for degree in (1,2):
        design=np.vander((x-center)/1000,degree+1)
        beta=np.linalg.lstsq(design/weights[:,None],values/weights,rcond=None)[0]
        errors=out-np.polyval(beta,(t-center)/1000)
        result["constant" if degree==1 else "quadratic"]={
            "rms":float(np.sqrt(np.mean(errors**2))),
            "mean":float(np.mean(errors)),
            "median_by_sector":{str(s):float(np.median([e for r,e in zip(followup,errors) if r["sector"]==s]))
                                for s in sorted(TEST)},
            "frozen_coefficients":beta.tolist(),"center_epoch":float(center)}
    return result


def main(root,output,metadata,pilot_path):
    manifests={120:json.loads((metadata/"fits-manifest.json").read_bytes()),
               20:json.loads((metadata/"fast-fits-manifest.json").read_bytes())}
    expected={120:HISTORICAL|TEST,20:{28,29,96}|TEST}
    for depth, rows in manifests.items():
        if len(rows)!=len(expected[depth]) or {r["sector"] for r in rows}!=expected[depth]:
            raise ValueError("Unexpected cadence sector manifest")
    data={}
    for cadence, manifests_by_cadence in manifests.items():
        for item in manifests_by_cadence:
            for epoch,obs in read_file(root,item,cadence).items():
                data[cadence,item["sector"],epoch]=obs
    pilot_bytes=pilot_path.read_bytes()
    pilot=json.loads(pilot_bytes)
    offsets={(120,r["sector"],r["epoch"]):r["btjd_tdb"]-REFERENCE-r["epoch"]*PERIOD
             for r in pilot["timings"] if r["sector"] in HISTORICAL}
    training={k:v for k,v in data.items() if k[0]==120 and k[1] in HISTORICAL}
    geometry=DEFAULT_LIMB
    for _ in range(3):
        geometry=fit_shared_geometry(training,offsets,DEFAULT_LIMB)
        grid=np.linspace(-.16,.16,2767)
        template=(grid,shape(geometry,DEFAULT_LIMB,120,grid,0))
        offsets={k:measure(v,template)[0] for k,v in training.items()}
    alternate_limb=(.5,.14)
    alternate=fit_shared_geometry(training,offsets,alternate_limb)
    models={cadence:[(grid,shape(g,l,cadence,grid,0))
                      for g,l in ((geometry,DEFAULT_LIMB),(alternate,alternate_limb))]
            for cadence in manifests}
    rows=[]
    for (cadence,sector,epoch),obs in sorted(data.items()):
        nominal,err=measure(obs,models[cadence][0])
        alt,_=measure(obs,models[cadence][1])
        rows.append({"cadence":cadence,"sector":sector,"epoch":epoch,
                     "btjd":REFERENCE+epoch*PERIOD+nominal,"formal_seconds":err,
                     "limb_sensitivity_seconds":(alt-nominal)*SECONDS})
    runs=Counter((r["cadence"],r["sector"]) for r in rows)
    index={(r["cadence"],r["epoch"]):r for r in rows}
    result={"shape":{"primary":geometry,"alternate":alternate,"order":["planet_radius_over_star","a_over_star","impact"]},
            "manifests":manifests,"input_pilot_sha256":sha256(pilot_bytes).hexdigest(),
            "times":rows,"comparisons":{}}
    print("Geometry",geometry,alternate, "counts",runs,flush=True)
    for c in (20,120):
        sample=[r for r in rows if r["cadence"]==c and r["sector"]==96]
        gold=np.array([n-2457000 for n in CONTROL])
        deviations=[(r["btjd"]-gold[np.argmin(abs(gold-r["btjd"]))])*SECONDS for r in sample
                    if np.min(abs(gold-r["btjd"]))<.01]
        if not deviations:
            raise ValueError("Published benchmark had no matching transits")
        result["comparisons"][str(c)]={
            "published_96_count":len(deviations),"published_96_residuals":deviations,
            "published_96_rms":float(np.sqrt(np.mean(np.square(deviations)))),
            "heldout_limb_median_abs":float(np.median([abs(r["limb_sensitivity_seconds"]) for r in rows
                                                      if r["cadence"]==c and r["sector"] in TEST])),
            "trends":trend_models(rows,c)}
        print(c,result["comparisons"][str(c)],flush=True)
    diffs=[(r["btjd"]-index[120,r["epoch"]]["btjd"])*SECONDS for r in rows
           if r["cadence"]==20 and r["sector"] in TEST and (120,r["epoch"]) in index]
    result["fast_minus_slow_holdout_seconds"]=diffs
    print("matched holdout cadence count, median absolute",len(diffs),np.median(abs(np.array(diffs))),flush=True)
    output.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n",encoding="utf-8")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("root",type=Path);p.add_argument("output",type=Path)
    p.add_argument("--metadata",type=Path,default=Path(__file__).resolve().parent)
    p.add_argument("--pilot",type=Path)
    args=p.parse_args()
    main(args.root,args.output,args.metadata,args.pilot or args.metadata/"wasp4-timing-pilot.json")
