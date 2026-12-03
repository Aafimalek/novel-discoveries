"""Evaluate the atlas classifiers on the independent Tabula Muris FACS pancreas data."""
import argparse
from collections import Counter
import csv
from hashlib import file_digest
import io
import json
from pathlib import Path
import struct
import zlib

import h5py
import numpy as np
from scipy import sparse

from islet_heldout_expression import choose_rows, confusion, features, logistic, norm_rows, read_counts
from islet_study_support import read_category


COMPRESSED = 13884067
UNCOMPRESSED = 99571196
CRC32 = 3333508255


def read_pancreas(member_path, annotation_path, source_names):
    data = read_tabula_tissue(member_path, annotation_path, source_names,
                            "Pancreas", COMPRESSED, UNCOMPRESSED, CRC32)
    if len(data[2]) != 1564 or len(set(data[3])) != 4:
        raise ValueError("Unexpected external cell or mouse count")
    return data


def read_tabula_tissue(member_path, annotation_path, source_names, tissue, compressed, uncompressed, crc32):
    fragment = member_path.read_bytes()
    if fragment[:4] != b"PK\x03\x04":
        raise ValueError("Missing ZIP local file header")
    filename_length, metadata_length = struct.unpack_from("<HH", fragment, 26)
    if fragment[30:30+filename_length] != f"FACS/{tissue}-counts.csv".encode():
        raise ValueError("Unexpected ZIP member filename")
    start = 30 + filename_length + metadata_length
    table = zlib.decompress(memoryview(fragment)[start:start+compressed], -15)
    if len(table) != uncompressed or zlib.crc32(table) != crc32:
        raise ValueError(f"{tissue} count table failed ZIP integrity check")

    with annotation_path.open(encoding="utf-8", newline="") as annotations:
        selected_cells = [row for row in csv.DictReader(annotations) if row["tissue"] == tissue]
    labels = np.asarray(["hematopoietic cell" if row["cell_ontology_class"] == "leukocyte"
                         else row["cell_ontology_class"] for row in selected_cells])
    samples = np.asarray([row["mouse.id"] for row in selected_cells])
    references = Counter(source_names)
    source_index = {name: i for i, name in enumerate(source_names) if references[name] == 1}
    records, gene_indices, observed = [], [], set()
    totals = np.zeros(len(labels), dtype=np.float64)
    with io.TextIOWrapper(io.BytesIO(table), encoding="utf-8", newline="") as stream:
        rows = csv.reader(stream)
        header = next(rows)
        positions = {cell: i for i, cell in enumerate(header)}
        positions = np.asarray([positions[row["cell"]] - 1 for row in selected_cells])
        for row in rows:
            gene = row[0]
            vector = np.asarray(row[1:], dtype=np.float32)[positions]
            if (vector < 0).any() or not np.all(np.isfinite(vector)):
                raise ValueError(f"Invalid expression values for {gene}")
            totals += vector
            if gene in source_index:
                if gene in observed:
                    raise ValueError(f"Duplicate external gene: {gene}")
                observed.add(gene)
                records.append(vector)
                gene_indices.append(source_index[gene])
    if not len(labels) or (totals <= 0).any():
        raise ValueError(f"Missing usable {tissue} expression counts")
    cc = np.vstack(records).T
    cc *= (10000 / totals).astype(np.float32)[:, None]
    np.log1p(cc, out=cc)
    return sparse.csr_matrix(cc), np.asarray(gene_indices), labels, samples


def sha256(path):
    with path.open("rb") as source:
        return file_digest(source, "sha256").hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("atlas", type=Path)
    p.add_argument("islet_results", type=Path)
    p.add_argument("zip_member", type=Path)
    p.add_argument("annotations", type=Path)
    p.add_argument("output", type=Path)
    a = p.parse_args()
    atlas_digest = sha256(a.atlas)
    pilot = json.loads(a.islet_results.read_text(encoding="utf-8"))
    if atlas_digest != pilot["hash_h5ad_sha256"]:
        raise ValueError("Training atlas differs from the main analysis")
    with h5py.File(a.atlas) as f:
        source_names = read_category(f["raw/var/feature_name"])
        external, matching, truth, mice = read_pancreas(a.zip_member, a.annotations, source_names)
        print(f"Tabula Muris external cohort has {len(truth):,} cells and {len(matching):,} shared unique genes.",
              flush=True)
        labels = read_category(f["obs/cell_type"])
        studies = read_category(f["obs/dataset"])
        rows, _ = choose_rows(labels, studies)
        reference = read_counts(f["raw/X"], rows)[:, matching]
        labels = labels[rows]
    classes = np.asarray(sorted(set(labels)))
    train_y, external_y = np.searchsorted(classes, labels), np.searchsorted(classes, truth)
    if not np.array_equal(classes[external_y], truth):
        raise ValueError("Unsupported external cell type")
    panel = features(reference, train_y, len(classes))
    train, test = norm_rows(reference[:, panel]), norm_rows(external[:, panel])
    pred, iterations = logistic(train, train_y, test, len(classes))
    centroids = np.vstack([np.asarray(train[train_y == i].mean(axis=0)).ravel() for i in range(len(classes))])
    centroids /= np.maximum(np.linalg.norm(centroids, axis=1, keepdims=True), 1e-12)
    comparator = (test @ centroids.T).argmax(axis=1)
    data = {
        "sha256": {"atlas": atlas_digest, "zip_member": sha256(a.zip_member),
                   "annotations": sha256(a.annotations)},
        "zip_crc32": f"{CRC32:08x}",
        "matching_genes": len(matching),
        "source_label_counts": dict(Counter(truth)),
        "logistic_fit_iterations": iterations,
        "models": {
            name: {
                mouse: confusion(external_y[keep], calls[keep], np.ones(keep.sum()),
                                 classes, mice[keep], {}, mouse)
                for mouse in [*sorted(set(mice)), "pooled"]
                for keep in [mice == mouse if mouse != "pooled" else np.ones(len(mice), dtype=bool)]
            }
            for name, calls in (("balanced_logistic", pred), ("cosine_centroid", comparator))
        },
    }
    a.output.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    for model, rows in data["models"].items():
        for mouse, result in rows.items():
            acinar = next(row for row in result["labels"] if row["label"] == "pancreatic acinar cell")
            print(model, mouse, acinar["n_test_sampled"], acinar["recall"], acinar["precision"],
                  acinar["top_confusion"], flush=True)


if __name__ == "__main__":
    main()
