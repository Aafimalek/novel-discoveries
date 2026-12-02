"""Measure study and sample support for rare labels in the versioned mouse islet atlas."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

import h5py
import numpy as np

from cellxgene_asset import RangeReader, URL, ETAG


FIELDS = ("cell_type", "cell_type_reannotatedIntegrated",
          "cell_type_originalDataset_unified", "dataset", "GEO_accession",
          "dataset__design__sample")
EXCLUDE = {"unknown", "cell", "pancreatic endocrine cell"}


def read_category(node):
    if isinstance(node, h5py.Dataset):
        return node.asstr()[:]
    vocabulary = node["categories"].asstr()[:]
    codes = node["codes"][:]
    if codes.min() < -1 or codes.max() >= len(vocabulary):
        raise ValueError(f"Invalid categorical codes in {node.name}")
    return np.append(vocabulary, "")[codes]


def study_support(fields):
    study = fields["dataset"]
    labels = fields["cell_type"]
    samples = fields["dataset__design__sample"]
    original = fields["cell_type_originalDataset_unified"]
    denominator = sum(label not in EXCLUDE for label in labels)
    rare = [label for label, count in Counter(labels).items()
            if label not in EXCLUDE and count <= denominator * 0.01]
    findings = {}
    for label in sorted(rare):
        mask = labels == label
        rows = []
        for held in sorted(set(study[mask])):
            seen = study == held
            in_fold = mask & seen
            sample_counts = Counter(samples[in_fold])
            rows.append({
                "study": held,
                "cells": int(in_fold.sum()),
                "samples": len(sample_counts),
                "cell_counts_by_sample": dict(sample_counts),
                "original_harmonized_annotations": dict(Counter(original[in_fold])),
                "other_study_cells": int((mask & ~seen).sum()),
                "other_studies": len(set(study[mask & ~seen])),
                "eligible": (int(in_fold.sum()) >= 20 and len(sample_counts) >= 2
                             and int((mask & ~seen).sum()) >= 50
                             and len(set(study[mask & ~seen])) >= 2),
            })
        findings[label] = {"cells": int(mask.sum()), "studies": len(rows), "folds": rows}
    return {
        "input": {"asset_url": URL, "etag": ETAG, "n_cells": len(labels),
                  "columns_sha256": {name: sha256(json.dumps(values.tolist(), ensure_ascii=False).encode("utf-8")).hexdigest()
                                     for name, values in fields.items()}},
        "cohort_cells": denominator,
        "excluded_labels": sorted(EXCLUDE),
        "source_labels": dict(Counter(labels)),
        "distinct_studies": len(set(study)),
        "distinct_samples": len(set(samples)),
        "rare_labels": findings,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--cache", type=Path)
    parser.add_argument("--h5ad", type=Path)
    args = parser.parse_args()
    if bool(args.cache) == bool(args.h5ad):
        parser.error("provide either --cache or --h5ad")
    with h5py.File(args.h5ad or RangeReader(args.cache), "r") as handle:
        fields = {name: read_category(handle[f"obs/{name}"]) for name in FIELDS}
    if len(set(map(len, fields.values()))) != 1 or len(fields["cell_type"]) != 301796:
        raise ValueError("Column lengths differ from the published atlas")
    result = study_support(fields)
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
                           encoding="utf-8")
    for name, data in result["rare_labels"].items():
        print(name, data["cells"], data["studies"],
              [(row["study"], row["cells"], row["samples"], row["eligible"]) for row in data["folds"]], flush=True)


if __name__ == "__main__":
    main()
