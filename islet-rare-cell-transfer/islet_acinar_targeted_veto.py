"""Test an erythroid veto calibrated only on non-target mice and atlas studies."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

import h5py
import numpy as np
from scipy import sparse

from islet_expand_erythroid_class import LABEL, MCA_LABEL, mca_inputs, scoring, sha
from islet_heldout_expression import choose_rows, features, logistic, norm_rows, read_counts
from islet_senis_check import read_senis
from islet_study_support import read_category
from islet_tabula_muris_check import read_pancreas, read_tabula_tissue


def centroid(rows):
    vector = np.asarray(rows.mean(axis=0)).ravel()
    return vector / np.linalg.norm(vector)


def assess(matrix, matches, truth, label, raw, genes, labels, studies, aorta, aorta_match):
    matches, aorta_match = np.asarray(matches), np.asarray(aorta_match)
    shared = np.intersect1d(matches, aorta_match)
    classes, y = np.unique(labels, return_inverse=True)
    panel = features(raw[:, shared], y, len(classes))
    x = norm_rows(raw[:, shared[panel]])
    target_map = {gene: i for i, gene in enumerate(matches)}
    aorta_map = {gene: i for i, gene in enumerate(aorta_match)}
    xt = norm_rows(matrix[:, [target_map[gene] for gene in shared[panel]]])
    xr = norm_rows(aorta[:, [aorta_map[gene] for gene in shared[panel]]])

    base, _ = logistic(x, y, xt, len(classes))
    expanded_y = np.concatenate([y, np.full(xr.shape[0], len(classes), dtype=int)])
    expanded, _ = logistic(sparse.vstack([x, xr], format="csr"), expanded_y, xt, len(classes)+1)
    acinar = labels == LABEL
    x_acinar, acinar_studies = x[acinar], studies[acinar]
    erythroid_center = centroid(xr)
    oof = np.empty(x_acinar.shape[0])
    for study in sorted(set(acinar_studies)):
        held = acinar_studies == study
        direction = erythroid_center - centroid(x_acinar[~held])
        oof[held] = x_acinar[held] @ direction
    # Positive margin favors erythrocyte. The 99th-percentile cutoff is fixed before
    # evaluation and is computed inside the source atlas without target outcomes.
    cutoff = max(0.0, float(np.quantile(oof, .99)))
    target_margin = xt @ (erythroid_center - centroid(x_acinar))
    base_names = classes[base]
    train_names = np.concatenate([classes, ["erythrocyte"]])
    expanded_names = train_names[expanded]
    veto = (base_names == LABEL) & (target_margin > cutoff)
    protected = np.where(veto, "erythrocyte", base_names)
    return {
        "reference_labels": dict(Counter(truth)),
        "shared_gene_count": len(shared),
        "training_selected_gene_sha256": sha256(
            "\n".join(genes[shared[panel]]).encode()
        ).hexdigest(),
        "oof_acinar_cells": len(oof), "oof_studies": sorted(set(acinar_studies)),
        "cutoff": cutoff,
        "baseline": scoring(truth, base_names, label),
        "expanded": scoring(truth, expanded_names, label),
        "targeted_veto": scoring(truth, protected, label),
        "vetoes_by_reference_label": dict(Counter(truth[veto])),
    }


def main(args):
    names = ("atlas", "mca_counts", "mca_labels", "pancreas", "aorta", "tabula_labels", "droplet", "facs")
    digests = {name: sha(getattr(args, name)) for name in names}
    if digests["atlas"] != "e7a080698bfbd7a7ddfd01d4e400c1fbd7da4b022a731e38a5bd0e25055cf7ad":
        raise ValueError("Training atlas differs from the recorded study")
    with h5py.File(args.atlas, "r") as f:
        genes = read_category(f["raw/var/feature_name"])
        labels = read_category(f["obs/cell_type"])
        studies = read_category(f["obs/dataset"])
        rows, _ = choose_rows(labels, studies)
        raw = read_counts(f["raw/X"], rows)
    aorta, aorta_match, aorta_labels, mice = read_tabula_tissue(
        args.aorta, args.tabula_labels, genes, "Aorta", 3541737, 53529318, 2649861006
    )
    rbc = aorta_labels == "erythrocyte"
    if rbc.sum() != 91 or len(set(mice[rbc])) != 6:
        raise ValueError("Aorta erythrocyte composition differs from the recorded study")
    mca, m_match, _, m_labels, _ = mca_inputs(args.mca_counts, args.mca_labels, genes)
    tm, tm_match, tm_labels, _ = read_pancreas(args.pancreas, args.tabula_labels, genes)
    targets = {"mouse_cell_atlas": (mca, m_match, m_labels, MCA_LABEL),
               "tabula_muris": (tm, tm_match, tm_labels, LABEL)}
    for name in ("droplet", "facs"):
        mat, match, truth, donors, _, _ = read_senis(getattr(args, name), genes)
        if not set(donors).isdisjoint(mice[rbc]):
            raise ValueError(f"{name} shares training donors")
        targets[f"senis_{name}"] = (mat, match, truth, LABEL)
    outcomes = {}
    for name, fields in targets.items():
        result = assess(*fields, raw, genes, labels[rows], studies[rows], aorta[rbc], aorta_match)
        outcomes[name] = result
        print(name, {mode: [result[mode][key] for key in ("tp", "fp", "fn", "tn")]
                     for mode in ("baseline", "expanded", "targeted_veto")},
              "cutoff", result["cutoff"], flush=True)
    info = {"cohorts": outcomes, "input_sha256": digests, "oof_quantile": .99,
            "calibration_role": "atlas acinar scores leave one study out",
            "training_atlas_cells": len(rows), "aorta_erythrocyte_cells": int(rbc.sum())}
    args.output.write_text(json.dumps(info, indent=2, sort_keys=True) + "\n", encoding="utf-8")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("atlas", "mca_counts", "mca_labels", "pancreas", "aorta",
                 "tabula_labels", "droplet", "facs", "output"):
        p.add_argument(name, type=Path)
    main(p.parse_args())
