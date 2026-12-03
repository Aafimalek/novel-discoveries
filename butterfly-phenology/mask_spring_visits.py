"""Remove survey visits from observed site-years to compare date robustness."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

import numpy as np
import pandas as pd

SPECIES=("Orange-tip","Green Hairstreak","Dingy Skipper")
KEYS=["UKBMS_SITENO","YEAR","DAY","MONTH","START_TIME"]
STARTS={4:0,5:30,6:61}
SEED=20261202


def read_input(weekly,visits):
    counts=pd.concat(pd.read_excel(weekly,sheet_name=None,usecols=[*KEYS,"COMMON_NAME","VISIT_TOTAL"]).values())
    visits=pd.read_excel(visits,usecols=KEYS)
    counts=counts.loc[(counts["COMMON_NAME"].isin(SPECIES)) & counts["MONTH"].isin(STARTS)]
    visits=visits.loc[visits["MONTH"].isin(STARTS)].copy()
    visits["spring_day"]=visits["MONTH"].map(STARTS)+visits["DAY"]
    frames={}
    for name in SPECIES:
        selected=counts.loc[counts["COMMON_NAME"]==name].drop(columns="COMMON_NAME")
        selected=selected.groupby(KEYS,as_index=False,dropna=False)["VISIT_TOTAL"].sum()
        if selected["VISIT_TOTAL"].isna().any() or (selected["VISIT_TOTAL"]<0).any():
            raise ValueError("Invalid butterfly counts")
        frames[name]=visits.merge(selected,on=KEYS,how="outer",indicator=True)
    return frames


def timing(day,count,keep):
    day,count=day[keep],count[keep]
    positive=count>0
    if not positive.any():
        return None
    return day[positive][0],day[np.argmax(count)]


def run_one(frame):
    unmatched=int((frame["_merge"]=="right_only").sum())
    confirmed=frame.loc[frame["_merge"]!="right_only"].copy()
    confirmed["VISIT_TOTAL"]=confirmed["VISIT_TOTAL"].fillna(0)
    rng=np.random.default_rng(SEED)
    rows=[]
    for (site,year),group in confirmed.groupby(["UKBMS_SITENO","YEAR"]):
        group=group.groupby("spring_day",as_index=False)["VISIT_TOTAL"].max().sort_values("spring_day")
        days=group["spring_day"].to_numpy(int)
        values=group["VISIT_TOTAL"].to_numpy(int)
        if len(days)<9 or days.min()>12 or days.max()<80 or (values>0).sum()<3:
            continue
        ids=np.arange(len(days))
        anchor=timing(days,values,ids)
        no_early=timing(days,values,ids[2:])
        random=[]
        for _ in range(99):
            drop=rng.choice(ids,2,replace=False)
            res=timing(days,values,ids[~np.isin(ids,drop)])
            random.append(np.subtract(res,anchor).tolist())
        rows.append({"site":int(site),"year":int(year),"visit_count":len(days),
                     "first_day":int(anchor[0]),"peak_day":int(anchor[1]),
                     "removed_dates":days[:2].tolist(),
                     "early_shift":np.subtract(no_early,anchor).tolist(),
                     "random_mean_shift":np.mean(random,axis=0).tolist()})
    changes=np.array([row["early_shift"] for row in rows])
    random=np.array([row["random_mean_shift"] for row in rows])
    return {"site_years":rows,"sites":len({row["site"] for row in rows}),
            "unmatched_positive_count_keys":unmatched,
            "fraction_shifted_by_early_removal":np.mean(changes>0,axis=0).tolist(),
            "mean_early_shift_days":changes.mean(axis=0).tolist(),
            "mean_random_shift_days":random.mean(axis=0).tolist()}


def main(a):
    out={"sha256":{kind:sha256(getattr(a,kind).read_bytes()).hexdigest() for kind in ("weekly","visits")},
         "seed":SEED,"random_draws_per_site_year":99,"outcomes":{}}
    for name,frame in read_input(a.weekly,a.visits).items():
        result=run_one(frame)
        out["outcomes"][name]=result
        print(name,len(result["site_years"]),result["sites"],result["unmatched_positive_count_keys"],
              result["fraction_shifted_by_early_removal"],result["mean_early_shift_days"],
              result["mean_random_shift_days"],flush=True)
    a.output.write_text(json.dumps(out,indent=2,sort_keys=True)+"\n",encoding="utf-8")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for field in ("weekly","visits","output"):
        p.add_argument(field,type=Path)
    main(p.parse_args())
