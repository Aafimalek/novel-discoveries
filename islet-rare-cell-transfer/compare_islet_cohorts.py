"""Verify exact binary counts and compare acinar label transfer across three cohorts."""
import argparse
import json
from pathlib import Path


ACINAR="pancreatic acinar cell"


def read(path):
    return json.loads(path.read_bytes())


def table(tp,fp,fn,tn):
    sensitivity=tp/(tp+fn)
    fpr=fp/(fp+tn)
    prior=.01
    return {"tp":tp,"fp":fp,"fn":fn,"tn":tn,"prevalence":(tp+fn)/(tp+fp+fn+tn),
            "precision":tp/(tp+fp),"recall":sensitivity,"false_positive_rate":fpr,
            "precision_at_one_percent_if_rates_held":sensitivity*prior/(sensitivity*prior+fpr*(1-prior))}


def confusion(mat,i):
    tp=mat[i][i]
    fn=sum(mat[i])-tp
    fp=sum(row[i] for row in mat)-tp
    return table(tp,fp,fn,sum(map(sum,mat))-(tp+fp+fn))


def main(args):
    n=read(args.nod)
    t=read(args.tabula)
    m=read(args.mca)
    nod=confusion(n["confusion"],n["labels"].index(ACINAR))
    tm=t["models"]["balanced_logistic"]["pooled"]
    tabula=confusion(tm["weighted_confusion"],tm["label_order"].index(ACINAR))
    log=m["models"]["logistic"]
    mca=table(*(log[k] for k in ("tp","fp","fn","tn")))
    erythroid=[k for k in m["author_label_counts"] if k.startswith("Erythroblast_")]
    count=sum(m["author_label_counts"][k] for k in erythroid)
    errors=sum(log["false_positive_reference_labels"].get(k,0) for k in erythroid)
    other=table(mca["tp"],mca["fp"]-errors,mca["fn"],mca["tn"]-count+errors)
    assert (nod["tp"],nod["fp"],nod["fn"],nod["tn"])==(64,83,1,53542)
    assert (tabula["tp"],tabula["fp"],tabula["fn"],tabula["tn"])==(179,11,3,1371)
    assert (mca["tp"],mca["fp"],mca["fn"],mca["tn"])==(258,220,2,3130)
    assert (count,errors)==(817,211)
    cent=m["models"]["centroid"]
    assert (cent["tp"],cent["fp"],cent["fn"],cent["tn"])==(258,108,2,3242)
    assert sum(cent["false_positive_reference_labels"].get(k,0) for k in erythroid)==100
    assert sum(m["author_label_counts"].values())==m["paired_cells"]==3610
    data={"balanced_logistic":{"nod":nod,"tabula_muris":tabula,"mouse_cell_atlas":mca,
                               "mouse_cell_atlas_excluding_reference_erythroblasts":other},
          "mouse_cell_atlas_reference_erythroblasts":count,
          "mouse_cell_atlas_erythroblast_false_positives":errors}
    if args.output:
        args.output.write_text(json.dumps(data,indent=2,sort_keys=True)+"\n",encoding="utf-8")
    print("Verified 64/147 NOD, 179/190 Tabula Muris, and 258/478 MCA acinar precision counts.")
    print(f"Verified 211/220 MCA logistic false positives had reference erythroblast labels. Conditional precision {other['precision']:.1%}.")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("nod","tabula","mca"):
        p.add_argument(name,type=Path)
    p.add_argument("--output",type=Path)
    main(p.parse_args())
