"""Compare first-sighting and peak trends across fixed sites and time windows."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from zipfile import ZipFile

import numpy as np
import pandas as pd

SPECIES=("Anthocharis cardamines","Callophrys rubi","Erynnis tages")
METRICS=["FIRSTDAY","PEAKDAY"]
EARLY_LAST=1994
TOLERANCE=1.0
SEED=20261202


def slopes(frame):
    years=frame["YEAR"].to_numpy(dtype=float)
    centered=years-years.mean()
    result=10*(centered @ frame[METRICS].to_numpy(dtype=float))/(centered @ centered)
    return result.tolist()


def is_long(frame,n,span):
    return len(frame)>=n and frame["YEAR"].max()-frame["YEAR"].min()>=span


def block_quantiles(records):
    groups={}
    for grid,values in records:
        groups.setdefault(grid,[]).append(values)
    data=[np.asarray(rows,float) for _,rows in sorted(groups.items())]
    if len(data)<4:
        return None
    rng=np.random.default_rng(SEED)
    medians=[]
    for draw in rng.integers(0,len(data),size=(5000,len(data))):
        joined=np.concatenate([data[idx] for idx in draw])
        medians.append(np.median(joined,axis=0))
    return np.quantile(medians,[.025,.975],axis=0).T.tolist()


def estimates(df):
    outputs={}
    for name,group in df.groupby("SPECIES_NAME"):
        long_sites=[]
        paired_sites=[]
        for site,rows in group.groupby("SITENO"):
            if not is_long(rows,20,25):
                continue
            grids=rows["GRIDREF"].str[:2].mode()
            if len(grids)!=1 or len(grids.iloc[0])!=2:
                continue
            grid=grids.iloc[0]
            first,peak=slopes(rows)
            long_sites.append({"site":int(site),"grid":grid,"n":len(rows),
                               "first":first,"peak":peak,"lag":first-peak})
            early=rows[rows["YEAR"]<=EARLY_LAST]
            late=rows[rows["YEAR"]>EARLY_LAST]
            if not is_long(early,8,10) or not is_long(late,15,18):
                continue
            a,b=[np.subtract(*slopes(window)) for window in (early,late)]
            paired_sites.append({"site":int(site),"grid":grid,"n_early":len(early),"n_late":len(late),
                                 "early_lag":a,"late_lag":b,"delta_lag":b-a})
        ranges=block_quantiles([(item["grid"],[item["lag"]]) for item in long_sites])
        interval=ranges[0] if ranges else None
        paired_range=block_quantiles([(item["grid"],[item["early_lag"],item["late_lag"],item["delta_lag"]])
                                      for item in paired_sites])
        outputs[name]={
            "long_sites":long_sites,"paired_sites":paired_sites,
            "long_interval":interval,
            "within_working_tolerance":bool(interval and -TOLERANCE < interval[0] <= interval[1] < TOLERANCE),
            "long_median_lag":float(np.median([r["lag"] for r in long_sites])),
            "paired_medians":[float(np.median([item[k] for item in paired_sites]))
                              for k in ("early_lag","late_lag","delta_lag")] if paired_sites else None,
            "paired_intervals":paired_range,
        }
        print(name,len(long_sites),outputs[name]["long_median_lag"],interval,len(paired_sites),
              outputs[name]["paired_medians"],paired_range,flush=True)
    return outputs


def main(a):
    with ZipFile(a.source) as archive, archive.open("data/ukbmsphenology2024.csv") as stream:
        df=pd.read_csv(stream,encoding="cp1252",low_memory=False)
    frame=df.loc[df["SPECIES_NAME"].isin(SPECIES)].copy()
    for col in [*METRICS,"YEAR","MEAN_FLIGHT_DATE"]:
        frame[col]=pd.to_numeric(frame[col],errors="coerce")
    frame=frame.dropna(subset=["SITENO","GRIDREF","YEAR",*METRICS,"MEAN_FLIGHT_DATE"])
    if frame.duplicated(["SPECIES_NAME","SITENO","YEAR"]).any():
        raise ValueError("Duplicate site-species-year")
    result={"input_sha256":sha256(a.source.read_bytes()).hexdigest(),
            "early_last_year":EARLY_LAST,"working_tolerance_days_per_decade":TOLERANCE,
            "resampling_seed":SEED,"resampling_draws":5000,"species":estimates(frame)}
    a.output.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n",encoding="utf-8")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source",type=Path)
    cli.add_argument("output",type=Path)
    main(cli.parse_args())
