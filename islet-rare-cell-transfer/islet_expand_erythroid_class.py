"""Add Tabula Muris aorta erythrocytes as a class and evaluate held-out pancreas data."""
import argparse
from collections import Counter
import json
from pathlib import Path

import h5py
import numpy as np
from scipy import sparse

from islet_heldout_expression import choose_rows, features, logistic, norm_rows, read_counts
from islet_mca_replication import LABEL, MCA_LABEL, mca_inputs, sha
from islet_study_support import read_category
from islet_tabula_muris_check import read_pancreas, read_tabula_tissue


def scoring(truth, prediction, annotation):
    valid = truth == annotation
    called = prediction == LABEL
    tp,fp,fn,tn = (int(cond.sum()) for cond in (valid&called,~valid&called,valid&~called,~valid&~called))
    return {"tp":tp,"fp":fp,"fn":fn,"tn":tn,
            "precision":tp/(tp+fp) if tp+fp else None,"recall":tp/(tp+fn),
            "extra_calls_by_reference_label":dict(Counter(truth[called&~valid])),
            "erythroid_predictions_by_reference_label":dict(Counter(truth[prediction=="erythrocyte"]))}


def test(name, matrix, match, truth, label, aorta, aorta_match, target, raw, labels, *, donors=None, paired_calls=False):
    shared=np.intersect1d(match,aorta_match)
    target_map={int(gene):i for i,gene in enumerate(match)}
    aorta_map={int(gene):i for i,gene in enumerate(aorta_match)}
    target_columns=np.array([target_map[g] for g in shared])
    aorta_columns=np.array([aorta_map[g] for g in shared])

    training_names, y=np.unique(labels,return_inverse=True)
    training=raw[:,shared]
    panel=features(training,y,len(training_names))
    x=norm_rows(training[:,panel])
    external=norm_rows(matrix[:,target_columns[panel]])
    base,_=logistic(x,y,external,len(training_names))
    erythroid=norm_rows(aorta[target][:,aorta_columns[panel]])
    expanded_x=sparse.vstack([x,erythroid],format="csr")
    expanded_y=np.r_[y,np.full(erythroid.shape[0],len(training_names),dtype=int)]
    updated,_=logistic(expanded_x,expanded_y,external,len(training_names)+1)
    baseline=training_names[base]
    revised=np.concatenate([training_names,["erythrocyte"]])[updated]
    summary={"shared_gene_count":len(shared),"feature_count":len(panel),
             "baseline":scoring(truth,baseline,label),"expanded":scoring(truth,revised,label),
             "old_acinar_to_new_erythroid_by_reference_label":dict(Counter(truth[(baseline==LABEL)&(revised=="erythrocyte")]))}
    if donors is not None:
        summary["by_donor"] = {}
        for donor in sorted(set(donors)):
            block = donors == donor
            reference = truth[block] == label
            counts = {}
            for scheme, predicted in (("baseline", baseline), ("expanded", revised)):
                called = predicted[block] == LABEL
                counts[scheme] = {key: int(mask.sum()) for key, mask in
                                  (("tp", reference & called), ("fp", ~reference & called),
                                   ("fn", reference & ~called), ("tn", ~reference & ~called))}
            if paired_calls:
                old_call = baseline[block] == LABEL
                new_call = revised[block] == LABEL
                gained = ~old_call & new_call
                lost = old_call & ~new_call
                counts["paired_call_changes"] = {
                    "reference_acinar_gained": int((reference & gained).sum()),
                    "reference_acinar_lost": int((reference & lost).sum()),
                    "other_reference_gained": int((~reference & gained).sum()),
                    "other_reference_lost": int((~reference & lost).sum()),
                    "non_acinar_labels_gained": dict(Counter(truth[block][~reference & gained])),
                    "non_acinar_labels_lost": dict(Counter(truth[block][~reference & lost])),
                }
            summary["by_donor"][str(donor)] = counts
    print(name,summary,flush=True)
    return summary


def main(args):
    digests={k:sha(getattr(args,k)) for k in ("atlas","mca_counts","mca_labels","pancreas","aorta","tabula_labels")}
    if digests["atlas"]!="e7a080698bfbd7a7ddfd01d4e400c1fbd7da4b022a731e38a5bd0e25055cf7ad":
        raise ValueError("Unexpected islet atlas")
    with h5py.File(args.atlas,"r") as h5:
        genes=read_category(h5["raw/var/feature_name"])
        all_labels=read_category(h5["obs/cell_type"])
        studies=read_category(h5["obs/dataset"])
        rows,_=choose_rows(all_labels,studies)
        training=read_counts(h5["raw/X"],rows)
        labels=all_labels[rows]
    aorta, a_match, a_labels, a_mice=read_tabula_tissue(
        args.aorta,args.tabula_labels,genes,"Aorta",3541737,53529318,2649861006)
    rbc=a_labels=="erythrocyte"
    if rbc.sum()!=91 or len(set(a_mice[rbc]))!=6:
        raise ValueError("Unexpected number of reference erythrocytes or donors")
    mca,m_match,_,m_labels,_=mca_inputs(args.mca_counts,args.mca_labels,genes)
    pancreas,p_match,p_labels,p_mice=read_pancreas(args.pancreas,args.tabula_labels,genes)
    results={
        "mouse_cell_atlas":test("mouse_cell_atlas",mca,m_match,m_labels,MCA_LABEL,aorta,a_match,rbc,training,labels),
        "tabula_muris":test("tabula_muris",pancreas,p_match,p_labels,LABEL,aorta,a_match,rbc,training,labels)
    }
    payload={"cohorts":results,"input_sha256":digests,"aorta_erythrocytes":int(rbc.sum()),
             "aorta_erythrocyte_counts_by_mouse":dict(Counter(a_mice[rbc])),
             "overlap_between_tabula_aorta_and_pancreas_mice":sorted(set(a_mice[rbc])&set(p_mice)),
             "islet_training_cells":len(labels),"seeded_target_cells_in_training":False}
    args.output.write_text(json.dumps(payload,indent=2,sort_keys=True)+"\n",encoding="utf-8")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("atlas","mca_counts","mca_labels","pancreas","aorta","tabula_labels","output"):
        p.add_argument(name,type=Path)
    main(p.parse_args())
