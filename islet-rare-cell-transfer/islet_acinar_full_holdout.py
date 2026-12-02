"""Score every eligible NOD atlas cell using the frozen whole-study model."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

import h5py
import numpy as np

from islet_acinar_error_audit import PANELS, TARGET, sample_table, describe
from islet_heldout_expression import choose_rows, features, logistic, norm_rows, read_counts
from islet_study_support import read_category

HELD = "8-16wNOD"


def fit(data, studies, labels, selected):
    remaining = selected[studies[selected] != HELD]
    other = labels[remaining]
    support = Counter(other)
    classes = np.asarray(sorted(label for label, n in support.items()
                                if n >= 50 and len(set(studies[remaining][other == label])) >= 2))
    remaining = remaining[np.isin(other, classes)]
    y = np.searchsorted(classes, labels[remaining])
    x = read_counts(data["raw/X"], remaining)
    panel = features(x, y, len(classes))
    coefs, bias = logistic(norm_rows(x[:, panel]), y, None, len(classes), parameters=True)
    return classes, panel, coefs, bias, len(remaining)


def score_all(data, eligible, panel, coefs, bias, gene_panels):
    predictions = []
    signals = {key: [] for key in gene_panels}
    for start in range(0, len(eligible), 4096):
        rows = eligible[start:start+4096]
        expression = read_counts(data["raw/X"], rows)
        x = norm_rows(expression[:, panel])
        predictions.append((x @ coefs + bias).argmax(axis=1))
        for label, indexes in gene_panels.items():
            signals[label].append(np.asarray(expression[:, indexes].mean(axis=1)).ravel())
        print(f"Scored {min(start+len(rows),len(eligible)):,} / {len(eligible):,} eligible held-out cells",
              flush=True)
    return np.concatenate(predictions), {k: np.concatenate(v) for k, v in signals.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("atlas", type=Path)
    parser.add_argument("reference", type=Path)
    parser.add_argument("output", type=Path)
    a = parser.parse_args()
    old = json.loads(a.reference.read_bytes())
    previous = old["folds"][HELD]["models"]["balanced_logistic"]
    with h5py.File(a.atlas, "r") as data:
        labels = read_category(data["obs/cell_type"])
        studies = read_category(data["obs/dataset"])
        samples = read_category(data["obs/dataset__design__sample"])
        originals = read_category(data["obs/cell_type_originalDataset_unified"])
        genes = read_category(data["raw/var/feature_name"])
        gene_panels = {name: [int(np.flatnonzero(genes == gene)[0]) for gene in members]
                       for name, members in PANELS.items()}
        chosen, weights = choose_rows(labels, studies)
        classes, panel, coefs, bias, n_train = fit(data, studies, labels, chosen)
        print("Frozen model ready", flush=True)
        eligible = np.flatnonzero((studies == HELD) & np.isin(labels, classes))
        prediction, signals = score_all(data, eligible, panel, coefs, bias, gene_panels)
        for col in ("n_genes", "log10_n_counts", "doublet_score", "mt_frac"):
            signals[col] = np.asarray(data[f"obs/{col}"][:], dtype=float)[eligible]
    y = np.searchsorted(classes, labels[eligible])
    match = np.isin(chosen, eligible)
    recheck = np.zeros((len(classes), len(classes)))
    index = np.searchsorted(eligible, chosen[match])
    np.add.at(recheck, (y[index], prediction[index]), weights[match])
    if classes.tolist() != previous["label_order"] or not np.array_equal(recheck, previous["weighted_confusion"]):
        raise ValueError("Predictions on the earlier sample differ")
    counted = np.zeros((len(classes), len(classes)), dtype=np.int64)
    np.add.at(counted, (y,prediction), 1)
    called = classes[prediction] == TARGET
    subset = labels[eligible]
    mice = samples[eligible]
    counts = sample_table(mice, subset, called, np.ones(len(subset)), originals[eligible], signals)
    competing={}
    for name in ("pancreatic stellate cell","pancreatic ductal cell"):
        category = subset == name
        observed = set(mice[category & called])
        competing[name] = {
            "extra_acinar_calls": describe(category & called, np.ones(len(subset)), signals),
            "other_same_label_in_the_same_samples": describe(
                category & ~called & np.isin(mice, sorted(observed)), np.ones(len(subset)),signals
            ),
        }
    i = classes.tolist().index(TARGET)
    tp, n_gold, n_pred = int(counted[i,i]), int(counted[i].sum()), int(counted[:,i].sum())
    data = {
        "source_atlas_sha256": old["hash_h5ad_sha256"],
        "previous_results_sha256": sha256(a.reference.read_bytes()).hexdigest(),
        "holdout": HELD, "training_cells": n_train, "eligible_test_cells": len(eligible),
        "matched_previous_test_sample": int(match.sum()), "labels": classes.tolist(),
        "confusion": counted.tolist(), "acinar_true_positives": tp, "acinar_reference_cells": n_gold,
        "acinar_calls": n_pred, "acinar_recall": tp/n_gold, "acinar_precision": tp/n_pred,
        "samples": counts, "competing_reference_labels": competing,
    }
    a.output.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"NOD acinar {tp}/{n_gold} recall, {tp}/{n_pred} precision", flush=True)


if __name__ == "__main__":
    main()
