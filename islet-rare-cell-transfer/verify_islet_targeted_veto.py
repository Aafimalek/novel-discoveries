"""Verify matched baselines and conservation of calls under the erythroid veto."""
import json
from math import isclose
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def read(name):
    return json.loads((ROOT/name).read_bytes())


def verify_score(metrics):
    tp, fp, fn, tn = (metrics[k] for k in ("tp", "fp", "fn", "tn"))
    assert min(tp, fp, fn, tn) >= 0
    precision = tp / (tp + fp) if tp + fp else None
    assert precision is not None and isclose(metrics["precision"], precision, rel_tol=1e-12)
    assert isclose(metrics["recall"], tp / (tp + fn), rel_tol=1e-12)
    return tp, fp, fn, tn


def main():
    trial = read("targeted-veto-results.json")
    prior = read("expanded-erythroid-results.json")
    older = read("senis-acinar-results.json")
    for previous in (prior, older):
        assert all(trial["input_sha256"][key] == value for key, value in previous["input_sha256"].items())
    assert trial["oof_quantile"] == .99
    assert trial["training_atlas_cells"] == 15116 and trial["aorta_erythrocyte_cells"] == 91
    combined = dict(prior["cohorts"])
    combined.update({f"senis_{name}": details["metrics"] for name, details in older["cohorts"].items()})
    assert set(combined) == set(trial["cohorts"])
    centroid = read("centroid-four-cohorts-results.json")
    assert centroid["training_cells"] == trial["training_atlas_cells"]
    assert centroid["input_sha256"] == trial["input_sha256"] and centroid["features"] == 700
    assert set(centroid["cohorts"]) == set(combined)
    for key, cohort in trial["cohorts"].items():
        base, expanded, veto = (verify_score(cohort[name]) for name in ("baseline", "expanded", "targeted_veto"))
        assert base == verify_score(combined[key]["baseline"])
        assert expanded == verify_score(combined[key]["expanded"])
        assert sum(base) == sum(veto) == sum(cohort["reference_labels"].values())
        label = "Acinar cell(Pancreas)" if key == "mouse_cell_atlas" else "pancreatic acinar cell"
        removed = cohort["vetoes_by_reference_label"]
        assert veto[0] == base[0] - removed.get(label, 0)
        assert veto[1] == base[1] - (sum(removed.values()) - removed.get(label, 0))
        assert base[0] + base[2] == veto[0] + veto[2] == cohort["reference_labels"][label]
        assert 0 <= cohort["cutoff"] < 2 and len(cohort["oof_studies"]) >= 2
        cs = centroid["cohorts"][key]
        cp, cf, cn, ct = verify_score(cs)
        assert cp + cn == base[0] + base[2] and cp + cf + cn + ct == sum(base)
        assert cs["shared_genes"] == cohort["shared_gene_count"]
        assert sum(cs["extra_calls_by_reference_label"].values()) == cf
        assert base == veto and not removed
        print(f"{key}: centroid {cp}/{cp+cf} correct calls and {cp}/{cp+cn} recall")
        print(f"{key}: selectively removed {base[1]-veto[1]} extra and {base[0]-veto[0]} correct acinar calls")


if __name__ == "__main__":
    main()
