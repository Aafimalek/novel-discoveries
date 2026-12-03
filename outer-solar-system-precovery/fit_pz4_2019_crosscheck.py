"""Test whether orbit fits with earlier candidates predict the withheld September 2022 source."""
import argparse
from datetime import datetime
from hashlib import sha256
import json
from math import hypot
from pathlib import Path

from astropy.utils import iers

from fit_pz4_orbit import Dynamics, fit, forecast, read_json


def main(a):
    iers.conf.auto_download=False
    catalog=read_json(a.catalog)[0]["ADES_DF"]
    earlier=read_json(a.earlier)
    sep=read_json(a.september)
    if len(catalog)!=21 or len(earlier)!=3:
        raise ValueError("Expected the original catalog and three separately reduced candidates")
    dates=[r["obstime"] for r in earlier]
    if len({d[:10] for d in dates})!=3 or any(not date.startswith("2019") for date in dates):
        raise ValueError("Expected three distinct nights in 2019")
    probes=[*earlier,sep]
    model=Dynamics(a.orbit_inputs,catalog,probes,False)
    original,state,cov=fit(model,catalog,model.seed(catalog,40),.15,.05)
    base=forecast(model,probes,state,cov)
    combined,final_state,final_cov=fit(model,catalog+earlier,state,.15,.05)
    predictions=forecast(model,probes,final_state,final_cov)
    omissions={}
    for i,row in enumerate(earlier):
        rest=[other for j,other in enumerate(earlier) if j!=i]
        _,trial,trial_cov=fit(model,catalog+rest,state,.15,.05)
        omitted,sept=forecast(model,[row,sep],trial,trial_cov)
        omissions[row["obstime"]]={"withheld_2019":omitted,"withheld_september":sept}
    first=min(datetime.fromisoformat(r["obstime"]) for r in catalog)
    last=max(datetime.fromisoformat(r["obstime"]) for r in catalog)
    new=datetime.fromisoformat(min(dates))
    packed={"catalog_only":original,"catalog_only_predictions":base,
            "catalog_plus_three_2019":combined,"with_2019_predictions":predictions,
            "leave_each_2019_night_out":omissions,
            "earliest_candidate_days_before_catalog":(first-new).total_seconds()/86400,
            "arc_if_earliest_candidate_adopted_days":(last-new).total_seconds()/86400,
            "input_sha256":{key:sha256(getattr(a,key).read_bytes()).hexdigest()
                            for key in ("catalog","earlier","september")}}
    a.output.write_text(json.dumps(packed,indent=2,sort_keys=True)+"\n",encoding="utf-8")
    for title,data in (("catalog only",base),("catalog plus 2019",predictions)):
        last=data[-1]
        print(title,"September held-out difference",hypot(*last["observed_minus_predicted_arcsec_xy"]),
              "arcsec and Mahalanobis radius",last["predictive_distance_sigma"],flush=True)
    for stamp,row in omissions.items():
        f=row["withheld_2019"]
        print("withheld",stamp,hypot(*f["observed_minus_predicted_arcsec_xy"]),
              "arcsec; normalized",f["predictive_distance_sigma"],flush=True)
    print("archival days gained",packed["earliest_candidate_days_before_catalog"],flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("orbit_inputs","catalog","earlier","september","output"):
        p.add_argument(name,type=Path)
    main(p.parse_args())
