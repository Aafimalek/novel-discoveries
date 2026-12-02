"""Localize previously replayed acinar label errors by sample and marker panel."""
import argparse
from collections import Counter
from hashlib import file_digest, sha256
import json
from pathlib import Path

import h5py
import numpy as np

from islet_heldout_expression import choose_rows, features, logistic, norm_rows, read_counts
from islet_study_support import read_category

TARGET = "pancreatic acinar cell"
STUDIES = ("8-16wNOD", "db/db", "mSTZ")
PANELS = {
    "acinar": ("Cpa1", "Prss2", "Cela3b", "Amy2a5", "Pnlip"),
    "ductal": ("Krt19", "Sox9", "Krt8", "Krt18"),
    "stellate": ("Col1a1", "Col3a1", "Dcn", "Lum"),
}


def describe(mask, weight, measures):
    return {
        "sampled_cells": int(mask.sum()),
        "weighted_cells": float(weight[mask].sum()),
        "weighted_median": {
            key: weighted_median(value[mask], weight[mask]) for key, value in measures.items()
        } if mask.any() else {},
    }


def weighted_median(values, weights):
    valid = np.isfinite(values)
    values, weights = values[valid], weights[valid]
    if not len(values):
        return None
    order = np.argsort(values, kind="stable")
    half = weights.sum() / 2
    return float(values[order[np.searchsorted(np.cumsum(weights[order]), half)]])


def sample_table(samples, labels, called, weights, originals, measures):
    by_sample = {}
    for sample in sorted(set(samples)):
        subset = samples == sample
        ref_acinar = labels == TARGET
        hit = subset & called
        true_positive = hit & ref_acinar
        false_positive = hit & ~ref_acinar
        expected_calls = weights[hit].sum()
        by_sample[sample] = {
            "true_positives": describe(true_positive, weights, measures),
            "false_positives": describe(false_positive, weights, measures),
            "misses": int((subset & ref_acinar & ~called).sum()),
            "weighted_precision": float(weights[true_positive].sum() / expected_calls)
                                 if expected_calls else None,
            "sampled_false_positive_labels": dict(Counter(labels[false_positive])),
            "sampled_original_labels_of_false_positives": dict(Counter(originals[false_positive])),
        }
    return by_sample


def audit(expression, study, samples, labels, weights, originals, measures, old):
    outcomes = {}
    for held in STUDIES:
        outer = study == held
        support = Counter(labels[~outer])
        classes = np.asarray(sorted(label for label, n in support.items()
                                    if n >= 50 and len(set(study[~outer & (labels == label)])) >= 2))
        known = np.isin(labels, classes)
        train, test = ~outer & known, outer & known
        truth, fitted = np.searchsorted(classes, labels[test]), np.searchsorted(classes, labels[train])
        train_expression = expression[train]
        panel = features(train_expression, fitted, len(classes))
        prediction, _ = logistic(norm_rows(train_expression[:, panel]), fitted,
                                 norm_rows(expression[test][:, panel]), len(classes))
        check = np.zeros((len(classes), len(classes)))
        np.add.at(check, (truth, prediction), weights[test])
        reference = old["folds"][held]["models"]["balanced_logistic"]
        if list(classes) != reference["label_order"] or not np.array_equal(
            check, reference["weighted_confusion"]
        ):
            raise ValueError(f"Published holdout predictions differ for {held}")
        called = classes[prediction] == TARGET
        tests = {name: value[test] for name, value in measures.items()}
        actual = labels[test]
        external = []
        for comparison in ("pancreatic stellate cell", "pancreatic ductal cell"):
            candidate = actual == comparison
            # Pair the comparisons within samples that contain an extra acinar call.
            affected = set(samples[test][candidate & called])
            same_samples = np.isin(samples[test], sorted(affected))
            external.append({
                "reference_label": comparison,
                "extra_acinar_calls": describe(candidate & called, weights[test], tests),
                "other_cells_with_same_label_in_affected_samples":
                    describe(candidate & ~called & same_samples, weights[test], tests),
            })
        outcomes[held] = {
            "samples": sample_table(samples[test], actual, called, weights[test], originals[test], tests),
            "by_competing_reference_label": external,
        }
        total_fp = sum(s["false_positives"]["weighted_cells"] for s in outcomes[held]["samples"].values())
        print(held, f"weighted extra acinar calls={total_fp:.3f}", flush=True)
    return outcomes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("atlas", type=Path)
    parser.add_argument("reference", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    old = json.loads(args.reference.read_text(encoding="utf-8"))
    with args.atlas.open("rb") as source:
        sha = file_digest(source, "sha256").hexdigest()
    if sha != old["hash_h5ad_sha256"]:
        raise ValueError("Changed atlas asset")
    with h5py.File(args.atlas, "r") as data:
        labels = read_category(data["obs/cell_type"])
        study = read_category(data["obs/dataset"])
        samples = read_category(data["obs/dataset__design__sample"])
        originals = read_category(data["obs/cell_type_originalDataset_unified"])
        rows, weight = choose_rows(labels, study)
        genes = read_category(data["raw/var/feature_name"])
        expression = read_counts(data["raw/X"], rows)
        metrics = {}
        for panel, symbols in PANELS.items():
            indexes = [np.flatnonzero(genes == symbol) for symbol in symbols]
            if any(len(x) != 1 for x in indexes):
                raise ValueError(f"Missing or ambiguous marker in {panel}: {symbols}")
            values = expression[:, [x[0] for x in indexes]]
            metrics[f"{panel}_log_normalized_expression"] = np.asarray(values.mean(axis=1)).ravel()
            metrics[f"{panel}_markers_detected"] = np.diff(values.tocsr().indptr)
        for column in ("log10_n_counts", "n_genes", "doublet_score", "mt_frac"):
            metrics[column] = np.asarray(data[f"obs/{column}"][:], dtype=float)[rows]
    results = audit(expression, study[rows], samples[rows], labels[rows], weight, originals[rows], metrics, old)
    args.output.write_text(json.dumps({
        "atlas_sha256": sha,
        "reference_results_sha256": sha256(args.reference.read_bytes()).hexdigest(),
        "marker_panels": PANELS,
        "caveat": "Retrospective source-label and sample-matched descriptive comparisons; ambient RNA was not measured.",
        "studies": results,
    }, sort_keys=True, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
