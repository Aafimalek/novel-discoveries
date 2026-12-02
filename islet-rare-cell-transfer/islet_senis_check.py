"""Test the expanded acinar label model in older, donor-disjoint Tabula Muris Senis mice."""
import argparse
from collections import Counter
import json
from pathlib import Path

import h5py
import numpy as np
from scipy import sparse

from islet_expand_erythroid_class import LABEL, test
from islet_heldout_expression import choose_rows, read_counts
from islet_mca_replication import sha
from islet_study_support import read_category
from islet_tabula_muris_check import read_tabula_tissue


EXPECTED = {
    "atlas": "e7a080698bfbd7a7ddfd01d4e400c1fbd7da4b022a731e38a5bd0e25055cf7ad",
    "aorta": "6fefc93e97c39d3ce7a9c141dc4f54a18b481dacad96b0101a7284b3ce3daeca",
    "tabula_labels": "1819d87f3754e99348e1cfa351d250970d1afe550fb054f29d48113ddc15c69b",
}


def category(handle, name):
    codes = handle["obs"][name]
    values = handle["uns"][name + "_categories"].asstr()[:]
    if (codes < 0).any() or (codes >= len(values)).any():
        raise ValueError(f"Missing category for {name}")
    return values[codes]


def read_senis(path, atlas_genes):
    with h5py.File(path, "r") as handle:
        age = category(handle, "age")
        older = np.isin(age, ["18m", "21m", "24m", "30m"])
        labels = category(handle, "cell_ontology_class")[older]
        mice = category(handle, "mouse.id")[older]
        genes = handle["raw.var"]["index"].astype(str)
        group = handle["raw.X"]
        if group.attrs["h5sparse_format"] != "csr":
            raise ValueError("Expected CSR counts")
        shape = tuple(group.attrs["h5sparse_shape"])
        counts = sparse.csr_matrix((group["data"][:], group["indices"][:], group["indptr"][:]),
                                   shape=shape)[older].astype(np.float32)
    if (labels == LABEL).sum() == 0 or not np.isfinite(counts.data).all():
        raise ValueError("Expected finite counts with acinar annotations")
    if (counts.data < 0).any() or not np.array_equal(counts.data, np.rint(counts.data)):
        raise ValueError("Expected nonnegative integer counts")
    totals = np.asarray(counts.sum(axis=1)).ravel()
    if (totals <= 0).any():
        raise ValueError("Encountered empty count row")
    atlas_counts = Counter(atlas_genes)
    target_counts = Counter(genes)
    source_index = {name: i for i, name in enumerate(atlas_genes) if atlas_counts[name] == 1}
    columns = [i for i, gene in enumerate(genes) if target_counts[gene] == 1 and gene in source_index]
    matched = np.asarray([source_index[genes[i]] for i in columns])
    selected = counts[:, columns].multiply((10000 / totals)[:, None]).tocsr()
    np.log1p(selected.data, out=selected.data)
    return selected, matched, labels, mice, age[older], int((~older).sum())


def main(args):
    if args.paired_calls and not args.by_donor:
        raise ValueError("Paired call counts require donor-level output")
    names = ("atlas", "aorta", "tabula_labels", "droplet", "facs")
    digests = {name: sha(getattr(args, name)) for name in names}
    if any(digests[name] != expected for name, expected in EXPECTED.items()):
        raise ValueError("Training inputs do not match the class-expansion experiment")
    with h5py.File(args.atlas, "r") as handle:
        genes = read_category(handle["raw/var/feature_name"])
        labels = read_category(handle["obs/cell_type"])
        studies = read_category(handle["obs/dataset"])
        rows, _ = choose_rows(labels, studies)
        raw = read_counts(handle["raw/X"], rows)
        training_labels = labels[rows]
    aorta, aorta_match, aorta_labels, aorta_mice = read_tabula_tissue(
        args.aorta, args.tabula_labels, genes, "Aorta", 3541737, 53529318, 2649861006
    )
    erythrocytes = aorta_labels == "erythrocyte"
    aorta_donors = set(aorta_mice[erythrocytes])
    if int(erythrocytes.sum()) != 91 or len(aorta_donors) != 6:
        raise ValueError("Unexpected aorta training composition")
    results = {}
    for assay in ("droplet", "facs"):
        matrix, matches, truth, mice, ages, excluded = read_senis(getattr(args, assay), genes)
        if aorta_donors.intersection(mice):
            raise ValueError("Test cohort shares an aorta training donor")
        metrics = test(assay, matrix, matches, truth, LABEL, aorta, aorta_match,
                       erythrocytes, raw, training_labels, donors=mice if args.by_donor else None,
                       paired_calls=args.paired_calls)
        results[assay] = {"reference_labels": dict(Counter(truth)), "cells_by_donor": dict(Counter(mice)),
                          "cells_by_age": dict(Counter(ages)), "excluded_younger_cells": excluded,
                          "metrics": metrics}
    payload = {"input_sha256": digests, "cohorts": results,
               "islet_training_cells": len(training_labels), "aorta_erythrocytes": int(erythrocytes.sum())}
    args.output.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("atlas", "aorta", "tabula_labels", "droplet", "facs", "output"):
        p.add_argument(name, type=Path)
    p.add_argument("--by-donor", action="store_true", help="Record donor-level confusion counts")
    p.add_argument("--paired-calls", action="store_true", help="Record individual acinar calls gained and lost")
    main(p.parse_args())
