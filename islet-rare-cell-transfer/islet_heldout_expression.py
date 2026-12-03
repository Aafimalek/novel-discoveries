"""Test recovery of rare mouse islet labels in whole-study holdouts."""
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
from scipy.optimize import minimize
from scipy.special import logsumexp

from islet_study_support import EXCLUDE, read_category, study_support

SEED = 20261202
CAP_PER_STUDY_LABEL = 256
FEATURES = 700
ROWS_PER_READ = 2048
RIDGE = 0.0005


def choose_rows(label, study):
    rng = np.random.default_rng(SEED)
    selected = []
    weights = np.zeros(len(label), dtype=np.float64)
    for held in sorted(set(study)):
        for category in sorted(set(label[study == held]) - EXCLUDE):
            pool = np.flatnonzero((study == held) & (label == category))
            choice = rng.choice(pool, min(len(pool), CAP_PER_STUDY_LABEL), replace=False)
            weights[choice] = len(pool) / len(choice)
            selected.extend(choice)
    picked = np.asarray(sorted(selected))
    return picked, weights[picked]


def read_counts(node, rows):
    if node.attrs["encoding-type"] != "csr_matrix":
        raise ValueError("Expected CSR counts")
    shape = tuple(node.attrs["shape"])
    ptr = node["indptr"][:]
    blocks = []
    for start in range(0, shape[0], ROWS_PER_READ):
        stop = min(start + ROWS_PER_READ, shape[0])
        chosen = rows[(rows >= start) & (rows < stop)]
        if len(chosen) == 0:
            continue
        base, end = ptr[start], ptr[stop]
        block = sparse.csr_matrix((node["data"][base:end], node["indices"][base:end],
                                   ptr[start:stop+1] - base),
                                  shape=(stop-start, shape[1]))[chosen-start].astype(np.float32)
        if not np.all(np.isfinite(block.data)) or (block.data < 0).any() or not np.allclose(
            block.data, np.round(block.data), atol=1e-5, rtol=0
        ):
            raise ValueError("Expected nonnegative integer expression counts")
        totals = np.asarray(block.sum(axis=1)).ravel()
        if (totals <= 0).any():
            raise ValueError("Empty expression row")
        block = block.multiply((10000 / totals)[:, None]).tocsr()
        np.log1p(block.data, out=block.data)
        blocks.append(block)
        if len(blocks) % 30 == 0:
            print(f"Read rows through {stop:,} of {shape[0]:,}", flush=True)
    return sparse.vstack(blocks, format="csr")


def norm_rows(matrix):
    length = np.sqrt(np.asarray(matrix.multiply(matrix).sum(axis=1)).ravel())
    return matrix.multiply((1 / np.where(length > 0, length, 1))[:, None]).tocsr()


def features(train, labels, n_classes):
    means = []
    variances = []
    for cls in range(n_classes):
        group = train[labels == cls]
        mean = np.asarray(group.mean(axis=0), dtype=np.float64).ravel()
        mean_square = np.asarray(group.multiply(group).mean(axis=0), dtype=np.float64).ravel()
        means.append(mean)
        variances.append(np.maximum(mean_square - mean**2, 0))
    # Both feature choice and classifier fitting use training cells only.
    strength = np.var(means, axis=0) / (np.mean(variances, axis=0) + 0.01)
    return np.argsort(-strength, kind="stable")[:FEATURES]


def logistic(train, labels, test, n_classes, parameters=False):
    n, k = train.shape
    weights = 1 / (n_classes * np.bincount(labels, minlength=n_classes)[labels])
    index = np.arange(n)
    weighted_y = np.zeros((n, n_classes))
    weighted_y[index, labels] = weights

    def loss(params):
        coefficients = params[:k*n_classes].reshape(k, n_classes)
        intercepts = params[k*n_classes:]
        logits = train @ coefficients + intercepts
        total = logsumexp(logits, axis=1)
        errors = np.exp(logits - total[:, None]) * weights[:, None] - weighted_y
        penalty = 0.5 * RIDGE * np.sum(coefficients**2)
        value = np.dot(weights, total - logits[index, labels]) + penalty
        gradient = train.T @ errors + RIDGE * coefficients
        return value, np.concatenate((gradient.ravel(), errors.sum(axis=0)))

    fit = minimize(loss, np.zeros((k+1)*n_classes), method="L-BFGS-B", jac=True,
                   options={"maxiter": 500, "gtol": 2e-7, "ftol": 1e-11})
    if not fit.success:
        raise ValueError(f"Logistic fit did not converge: {fit.message}")
    coefficients = fit.x[:k*n_classes].reshape(k, n_classes)
    intercepts = fit.x[k*n_classes:]
    if parameters:
        return coefficients, intercepts
    logits = test @ coefficients + intercepts
    return logits.argmax(axis=1), int(fit.nit)


def confusion(truth, prediction, weight, labels, samples, rare_folds, held):
    counts = np.zeros((len(labels), len(labels)), dtype=np.float64)
    np.add.at(counts, (truth, prediction), weight)
    rows = []
    total = counts.sum(axis=1)
    predicted = counts.sum(axis=0)
    true_positive = counts.diagonal()
    f1 = np.divide(2 * true_positive, total + predicted, out=np.zeros(len(labels)),
                   where=(total + predicted) != 0)
    for i, label in enumerate(labels):
        if not total[i]:
            continue
        mask = truth == i
        others = counts[i].copy()
        others[i] = 0
        rows.append({
            "label": label,
            "eligible_rare_fold": held in rare_folds.get(label, set()),
            "n_test_sampled": int(mask.sum()),
            "n_test_estimated": float(total[i]),
            "recall": float(true_positive[i] / total[i]),
            "precision": float(true_positive[i] / predicted[i]) if predicted[i] else 0.0,
            "f1": float(f1[i]),
            "top_confusion": labels[others.argmax()] if others.any() else None,
            "sample_recall": {
                sample: float(np.mean(prediction[mask & (samples == sample)] == i))
                for sample in sorted(set(samples[mask]))
            },
        })
    return {"label_order": labels.tolist(), "weighted_confusion": counts.tolist(),
            "weighted_macro_f1": float(f1[(total + predicted) > 0].mean()), "labels": rows}


def evaluate(expression, study, sample, label, weights, support):
    rare_folds = {
        name: {row["study"] for row in record["folds"] if row["eligible"]}
        for name, record in support["rare_labels"].items()
    }
    folds = {}
    for held in sorted(set(study)):
        outer = study == held
        label_support = Counter(label[~outer])
        classes = np.asarray(sorted(name for name, n in label_support.items()
                                    if n >= 50 and len(set(study[(~outer) & (label == name)])) >= 2))
        known = np.isin(label, classes)
        train, test = (~outer) & known, outer & known
        if len(classes) < 2 or not test.any():
            continue
        y_train, y_test = np.searchsorted(classes, label[train]), np.searchsorted(classes, label[test])
        train_raw = expression[train]
        panel = features(train_raw, y_train, len(classes))
        x = norm_rows(train_raw[:, panel])
        xt = norm_rows(expression[test][:, panel])
        prediction, iterations = logistic(x, y_train, xt, len(classes))
        center = np.vstack([np.asarray(x[y_train == i].mean(axis=0)).ravel()
                            for i in range(len(classes))])
        center /= np.where(np.linalg.norm(center, axis=1, keepdims=True) > 0,
                           np.linalg.norm(center, axis=1, keepdims=True), 1)
        baseline = (xt @ center.T).argmax(axis=1)
        checks = {key: confusion(y_test, p, weights[test], classes, sample[test], rare_folds, held)
                  for key, p in (("balanced_logistic", prediction), ("cosine_centroid", baseline))}
        folds[held] = {"train_cells": int(train.sum()), "test_cells": int(test.sum()),
                       "excluded_heldout_labels": dict(Counter(label[outer & ~known])),
                       "logistic_fit_iterations": iterations, "models": checks}
        print(f"{held}: train={train.sum():,} test={test.sum():,} "
              f"macro F1={checks['balanced_logistic']['weighted_macro_f1']:.3f}/"
              f"{checks['cosine_centroid']['weighted_macro_f1']:.3f}", flush=True)
    return folds


BARON_LABELS = {
    "alpha": "pancreatic A cell", "beta": "type B pancreatic cell",
    "delta": "pancreatic D cell", "gamma": "pancreatic PP cell",
    "ductal": "pancreatic ductal cell", "endothelial": "endothelial cell",
    "schwann": "Schwann cell", "acinar": "pancreatic acinar cell",
    "activated_stellate": "pancreatic stellate cell",
    "quiescent_stellate": "pancreatic stellate cell",
    "macrophage": "hematopoietic cell", "immune_other": "hematopoietic cell",
    "B_cell": "hematopoietic cell", "T_cell": "hematopoietic cell",
}


def evaluate_baron(expression, source_names, train_labels, paths):
    if len(paths) != 2:
        raise ValueError("Supply the two GEO mouse files from Baron et al.")
    with gzip.open(paths[0], "rt", newline="") as stream:
        names = next(csv.reader(stream))[3:]
    reference_counts, baron_counts = Counter(source_names), Counter(names)
    source_index = {name: i for i, name in enumerate(source_names) if reference_counts[name] == 1}
    overlap = [(i, source_index[name]) for i, name in enumerate(names)
               if name in source_index and baron_counts[name] == 1]
    baron_columns, reference_columns = (np.asarray(values) for values in zip(*overlap))
    labels = np.asarray(sorted(set(train_labels)))
    train_y = np.searchsorted(labels, train_labels)
    training_expression = expression[:, reference_columns]
    panel = features(training_expression, train_y, len(labels))
    train_x = norm_rows(training_expression[:, panel])
    baron_data, truth, samples, metadata = [], [], [], {}
    for path in paths:
        with path.open("rb") as stream:
            digest = file_digest(stream, "sha256").hexdigest()
        with gzip.open(path, "rt", newline="") as stream:
            rows = csv.reader(stream)
            if next(rows)[3:] != names:
                raise ValueError("The two Baron gene panels differ")
            counts = Counter()
            for row in rows:
                sample = path.name.split("_", 1)[0]
                name = BARON_LABELS[row[2]]
                if name not in labels:
                    raise ValueError(f"No reference label {name}")
                vector = np.asarray(row[3:], dtype=np.float64)
                if vector.size != len(names) or (vector < 0).any() or vector.sum() <= 0:
                    raise ValueError(f"Invalid external counts for {sample}")
                baron_data.append(np.log1p(10000 * vector[baron_columns[panel]] / vector.sum()))
                truth.append(name)
                samples.append(sample)
                counts[name] += 1
        metadata[path.name] = {"sha256": digest, "source_counts": dict(counts)}
    test_x = norm_rows(sparse.csr_matrix(baron_data))
    test_y = np.searchsorted(labels, truth)
    test_samples = np.asarray(samples)
    predicted, iterations = logistic(train_x, train_y, test_x, len(labels))
    center = np.vstack([np.asarray(train_x[train_y == i].mean(axis=0)).ravel()
                        for i in range(len(labels))])
    center /= np.maximum(np.linalg.norm(center, axis=1, keepdims=True), 1e-12)
    predictions = {"balanced_logistic": predicted,
                   "cosine_centroid": (test_x @ center.T).argmax(axis=1)}
    return {"geo_series": "GSE84133", "matching_unique_genes": len(overlap),
            "fit_iterations": iterations, "samples": metadata,
            "evaluation": {
                model: {s: confusion(test_y[test_samples == s], guess[test_samples == s],
                                     np.ones((test_samples == s).sum()), labels, test_samples[test_samples == s],
                                     {}, s) for s in sorted(set(samples))}
                for model, guess in predictions.items()
            }}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("h5ad", type=Path)
    parser.add_argument("support", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--baron", type=Path, nargs=2)
    args = parser.parse_args()
    from islet_study_support import FIELDS
    support = json.loads(args.support.read_text(encoding="utf-8"))
    with h5py.File(args.h5ad, "r") as handle:
        fields = {field: read_category(handle[f"obs/{field}"]) for field in FIELDS}
        if study_support(fields) != support:
            raise ValueError("The H5AD metadata disagree with the byte-range support audit")
        rows, weights = choose_rows(fields["cell_type"], fields["dataset"])
        expression = read_counts(handle["raw/X"], rows)
        gene_names = read_category(handle["raw/var/feature_name"])
    folds = evaluate(expression, fields["dataset"][rows],
                     fields["dataset__design__sample"][rows], fields["cell_type"][rows], weights, support)
    if len(folds) != support["distinct_studies"]:
        raise ValueError("A study was skipped")
    with args.h5ad.open("rb") as stream:
        digest = file_digest(stream, "sha256").hexdigest()
    data = {"hash_h5ad_sha256": digest, "n_selected": len(rows),
            "protocol": {"seed": SEED, "cap_per_study_label": CAP_PER_STUDY_LABEL,
                         "features_per_study": FEATURES, "ridge": RIDGE,
                         "expression_layer": "raw/X", "study": "dataset",
                         "sample": "dataset__design__sample", "label": "cell_type",
                         "excluded_labels": sorted(EXCLUDE)}, "folds": folds}
    if args.baron:
        data["external_baron"] = evaluate_baron(expression, gene_names, fields["cell_type"][rows], args.baron)
        print("External Baron study checked", flush=True)
    args.output.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
