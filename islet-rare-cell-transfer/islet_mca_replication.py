"""Test acinar label transfer against original adult Mouse Cell Atlas assignments."""
import argparse
from collections import Counter
import csv
import gzip
from hashlib import file_digest
import json
from pathlib import Path

import h5py
import numpy as np
from scipy import sparse

from islet_heldout_expression import choose_rows, features, logistic, norm_rows, read_counts
from islet_study_support import read_category


LABEL = "pancreatic acinar cell"
MCA_LABEL = "Acinar cell(Pancreas)"


def sha(path):
    with path.open("rb") as f:
        return file_digest(f,"sha256").hexdigest()


def mca_inputs(counts_path, annotations_path, gene_names):
    with annotations_path.open(encoding="utf-8-sig",newline="") as stream:
        reader = csv.DictReader(stream)
        cell_column = reader.fieldnames[1]
        all_labels = {}
        for row in reader:
            if row["Tissue"] != "Pancreas" or not row["Annotation"]:
                continue
            cell,label = row[cell_column],row["Annotation"]
            if cell in all_labels:
                raise ValueError(f"Duplicate assignment for {cell}")
            all_labels[cell] = label
    unique = Counter(gene_names)
    index = {name:i for i,name in enumerate(gene_names) if unique[name]==1}
    rows = []
    matches = []
    found = set()
    with gzip.open(counts_path,"rt",encoding="utf-8") as stream:
        cells = [value.strip('"') for value in stream.readline().split()]
        if len(cells)!=len(set(cells)):
            raise ValueError("Duplicate expression barcodes")
        columns = np.array([i for i,c in enumerate(cells) if c in all_labels])
        selected = np.array(cells)[columns]
        totals = np.zeros(len(selected),dtype=float)
        for line in stream:
            gene,counts = line.split(maxsplit=1)
            values = np.fromstring(counts,sep=" ",dtype=np.float32)
            if len(values)!=len(cells) or (values<0).any() or not np.isfinite(values).all():
                raise ValueError(f"Malformed counts for {gene}")
            values = values[columns]
            totals += values
            gene = gene.strip('"')
            if gene in index:
                if gene in found:
                    raise ValueError(f"Duplicate shared external gene {gene}")
                found.add(gene)
                matches.append(index[gene])
                rows.append(values)
    if not len(selected) or (totals<=0).any():
        raise ValueError("Missing cells or library totals")
    matrix = np.vstack(rows).T
    matrix *= (10000/totals).astype(np.float32)[:,None]
    np.log1p(matrix,out=matrix)
    return sparse.csr_matrix(matrix),np.asarray(matches),selected,np.array([all_labels[c] for c in selected]),len(cells)


def measure(prediction,truth):
    ref = truth==MCA_LABEL
    calls = prediction==LABEL
    tp,fn,fp,tn = (int(cond.sum()) for cond in (calls&ref,~calls&ref,calls&~ref,~calls&~ref))
    sensitivity = tp/(tp+fn)
    false_rate = fp/(tn+fp)
    return {"tp":tp,"fp":fp,"fn":fn,"tn":tn,
            "precision":tp/(tp+fp) if tp+fp else None,"recall":sensitivity,"false_positive_rate":false_rate,
            "false_positive_reference_labels":dict(Counter(truth[calls&~ref])),
            "missed_acinar_predictions":dict(Counter(prediction[~calls&ref]))}


def main(args):
    atlas_hash = sha(args.atlas)
    prior = json.loads(args.prior.read_bytes())
    if atlas_hash != prior["hash_h5ad_sha256"]:
        raise ValueError("Training input differs from the original atlas")
    with h5py.File(args.atlas) as atlas:
        genes = read_category(atlas["raw/var/feature_name"])
        external,matching,cells,truth,matrix_cells = mca_inputs(args.counts,args.annotations,genes)
        if sum(truth==MCA_LABEL)<10:
            raise ValueError("The external assay has fewer than ten original acinar assignments")
        labels = read_category(atlas["obs/cell_type"])
        studies = read_category(atlas["obs/dataset"])
        chosen,_ = choose_rows(labels,studies)
        print(f"{len(truth)} paired MCA cells, {sum(truth==MCA_LABEL)} acinar, {len(matching)} shared genes",flush=True)
        reference = read_counts(atlas["raw/X"],chosen)[:,matching]
    train_names = labels[chosen]
    classes,train_y = np.unique(train_names,return_inverse=True)
    panel = features(reference,train_y,len(classes))
    train = norm_rows(reference[:,panel])
    test = norm_rows(external[:,panel])
    call,iters = logistic(train,train_y,test,len(classes))
    centroids = np.vstack([np.asarray(train[train_y==i].mean(axis=0)).ravel() for i in range(len(classes))])
    centroids /= np.maximum(np.linalg.norm(centroids,axis=1,keepdims=True),1e-12)
    base = (test@centroids.T).argmax(axis=1)
    result = {"counts_matrix_cells":matrix_cells,"paired_cells":len(truth),"training_cells":len(chosen),
              "gene_intersection":len(matching),"author_label_counts":dict(Counter(truth)),
              "training_feature_count":len(panel),"logistic_iterations":iters,
              "models":{name:measure(classes[calls],truth) for name,calls in (("logistic",call),("centroid",base))},
              "sha256":{"atlas":atlas_hash,"raw_counts":sha(args.counts),"annotations":sha(args.annotations),
                        "earlier_atlas_results":sha(args.prior)}}
    args.output.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n",encoding="utf-8")
    print(json.dumps(result["models"],indent=2),flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("atlas","prior","counts","annotations","output"):
        cli.add_argument(name,type=Path)
    main(cli.parse_args())
