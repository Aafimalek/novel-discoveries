"""Compare atlas-only cosine centroids on the four class-expansion test cohorts."""
import argparse
import json

from pathlib import Path

import h5py
import numpy as np

from islet_acinar_targeted_veto import centroid
from islet_expand_erythroid_class import LABEL, MCA_LABEL, mca_inputs, scoring, sha
from islet_heldout_expression import choose_rows, features, norm_rows, read_counts
from islet_senis_check import read_senis
from islet_study_support import read_category
from islet_tabula_muris_check import read_pancreas, read_tabula_tissue


def run(args):
    names = ("atlas", "mca_counts", "mca_labels", "pancreas", "aorta",
             "tabula_labels", "droplet", "facs")
    digests = {name: sha(getattr(args, name)) for name in names}
    if digests["atlas"] != "e7a080698bfbd7a7ddfd01d4e400c1fbd7da4b022a731e38a5bd0e25055cf7ad":
        raise ValueError("Training atlas differs from the recorded study")
    with h5py.File(args.atlas, "r") as h5:
        genes = read_category(h5["raw/var/feature_name"])
        labels = read_category(h5["obs/cell_type"])
        studies = read_category(h5["obs/dataset"])
        rows, _ = choose_rows(labels, studies)
        raw = read_counts(h5["raw/X"], rows)
    _, aorta_genes, erythrocyte_labels, donor = read_tabula_tissue(
        args.aorta, args.tabula_labels, genes, "Aorta", 3541737, 53529318, 2649861006
    )
    aorta_donors = donor[erythrocyte_labels == "erythrocyte"]
    mca, mca_genes, _, mca_labels, _ = mca_inputs(args.mca_counts, args.mca_labels, genes)
    tm, tm_genes, tm_labels, _ = read_pancreas(args.pancreas, args.tabula_labels, genes)
    cohorts = {"mouse_cell_atlas": (mca, mca_genes, mca_labels, MCA_LABEL),
               "tabula_muris": (tm, tm_genes, tm_labels, LABEL)}
    for name in ("droplet", "facs"):
        matrix, matches, truth, mice, _, _ = read_senis(getattr(args, name), genes)
        if not set(mice).isdisjoint(aorta_donors):
            raise ValueError(f"{name} includes an aorta training donor")
        cohorts[f"senis_{name}"] = matrix, matches, truth, LABEL

    classes, y = np.unique(labels[rows], return_inverse=True)
    results = {}
    for name, (matrix, matches, truth, label) in cohorts.items():
        shared = np.intersect1d(matches, aorta_genes)
        panel = shared[features(raw[:, shared], y, len(classes))]
        source = norm_rows(raw[:, panel])
        idx = {gene: i for i, gene in enumerate(matches)}
        target = norm_rows(matrix[:, [idx[key] for key in panel]])
        centers = np.stack([centroid(source[y == k]) for k in range(len(classes))])
        prediction = classes[(target @ centers.T).argmax(axis=1)]
        record = scoring(truth, prediction, label)
        record["shared_genes"] = len(shared)
        results[name] = record
        print(name, {key: record[key] for key in ("tp", "fp", "fn", "tn")}, flush=True)
    args.output.write_text(json.dumps({"cohorts": results, "input_sha256": digests,
                                      "training_cells": len(rows), "features": 700},
                                     sort_keys=True, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("atlas", "mca_counts", "mca_labels", "pancreas", "aorta",
                 "tabula_labels", "droplet", "facs", "output"):
        p.add_argument(name, type=Path)
    run(p.parse_args())
