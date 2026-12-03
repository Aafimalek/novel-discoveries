"""Check a fixed erythroid-expression flag on two existing external tests."""
import argparse
from collections import Counter
import json
from pathlib import Path

import h5py
import numpy as np

from islet_heldout_expression import choose_rows, features, logistic, norm_rows, read_counts
from islet_mca_replication import LABEL, MCA_LABEL, mca_inputs, sha
from islet_study_support import read_category
from islet_tabula_muris_check import read_pancreas


# The target-cohort outcomes are never used to choose a marker or threshold.
MARKERS = ("Alas2", "Gypa", "Slc4a1", "Epb42", "Klf1")
THRESHOLD = 2


def counts(ref, calls):
    values = dict(zip(("tp", "fp", "fn", "tn"),
                      (int(a.sum()) for a in (ref & calls, ~ref & calls, ref & ~calls, ~ref & ~calls))))
    values["precision"] = values["tp"] / (values["tp"] + values["fp"])
    values["recall"] = values["tp"] / (values["tp"] + values["fn"])
    return values


def evaluate(name, external, matching, truth, acinar, genes, train, train_y, classes, expected):
    columns = np.flatnonzero(np.isin(genes[matching], MARKERS))
    missing = set(MARKERS) - set(genes[matching][columns])
    expected_missing = {"Epb42"} if name == "tabula_muris" else set()
    if missing != expected_missing:
        raise ValueError(f"Unexpected marker coverage in {name}: {missing}")
    hit = np.asarray((external[:, columns] > 0).sum(axis=1)).ravel()
    flag = hit >= THRESHOLD
    reference = train[:, matching]
    panel = features(reference, train_y, len(classes))
    pred, _ = logistic(norm_rows(reference[:, panel]), train_y,
                       norm_rows(external[:, panel]), len(classes))
    call = classes[pred] == LABEL
    ref = truth == acinar
    base = counts(ref, call)
    if (base["tp"], base["fp"], base["fn"], base["tn"]) != expected:
        raise ValueError(f"{name} classifier changed: {base}")
    flagged_calls = flag & call
    output = {"baseline": base, "with_abstention": counts(ref, call & ~flag),
              "n_eligible": len(ref), "n_flagged": int(flag.sum()), "missing_marker_columns": sorted(missing),
              "abstentions_among_acinar_calls_by_reference_label": dict(Counter(truth[flagged_calls])),
              "marker_detection_among_called_cells": {
                  "reference_acinar": np.bincount(hit[ref & call], minlength=len(MARKERS)+1).tolist(),
                  "reference_other": np.bincount(hit[~ref & call], minlength=len(MARKERS)+1).tolist()}}
    if name == "mouse_cell_atlas":
        erythroid = np.char.startswith(truth, "Erythroblast_")
        output["reference_erythroblast_cells"] = int(erythroid.sum())
        output["reference_erythroblasts_flagged"] = int((flag & erythroid).sum())
        output["reference_erythroblast_acinar_calls_flagged"] = int((flagged_calls & erythroid).sum())
    print(name, output, flush=True)
    return output


def main(args):
    digest = sha(args.atlas)
    if digest != "e7a080698bfbd7a7ddfd01d4e400c1fbd7da4b022a731e38a5bd0e25055cf7ad":
        raise ValueError("Unexpected training atlas")
    with h5py.File(args.atlas, "r") as hdf:
        genes = read_category(hdf["raw/var/feature_name"])
        labels = read_category(hdf["obs/cell_type"])
        studies = read_category(hdf["obs/dataset"])
        rows, _ = choose_rows(labels, studies)
        classes, train_y = np.unique(labels[rows], return_inverse=True)
        train = read_counts(hdf["raw/X"], rows)
    mca_matrix, mca_match, _, mca_labels, _ = mca_inputs(args.mca_counts, args.mca_labels, genes)
    results = {"mouse_cell_atlas": evaluate("mouse_cell_atlas", mca_matrix, mca_match, mca_labels,
                    MCA_LABEL, genes, train, train_y, classes, (258, 220, 2, 3130))}
    tab_matrix, tab_match, tab_labels, _ = read_pancreas(args.tabula_counts, args.tabula_labels, genes)
    results["tabula_muris"] = evaluate("tabula_muris", tab_matrix, tab_match, tab_labels,
                    LABEL, genes, train, train_y, classes, (179, 11, 3, 1371))
    payload = {"markers": list(MARKERS), "minimum_distinct_expressed_markers": THRESHOLD,
               "cohorts": results,
               "input_sha256": {key: digest if key == "atlas" else sha(getattr(args, key)) for key in
                        ("atlas", "mca_counts", "mca_labels", "tabula_counts", "tabula_labels")}}
    args.output.write_text(json.dumps(payload, indent=2, sort_keys=True)+"\n", encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for path in ("atlas", "mca_counts", "mca_labels", "tabula_counts", "tabula_labels", "output"):
        parser.add_argument(path, type=Path)
    main(parser.parse_args())
