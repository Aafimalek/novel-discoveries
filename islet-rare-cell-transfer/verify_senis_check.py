"""Verify the recorded Tabula Muris Senis comparison from its confusion counts."""
import json
from math import isclose
from pathlib import Path


ROOT = Path(__file__).resolve().parent
BASE = ("tp", "fp", "fn", "tn")


if __name__ == "__main__":
    trial = json.loads((ROOT / "senis-acinar-results.json").read_bytes())
    previous = json.loads((ROOT / "expanded-erythroid-results.json").read_bytes())
    for key in ("atlas", "aorta", "tabula_labels"):
        assert trial["input_sha256"][key] == previous["input_sha256"][key]
    assert trial["islet_training_cells"] == previous["islet_training_cells"]
    assert trial["aorta_erythrocytes"] == previous["aorta_erythrocytes"]
    for assay, result in trial["cohorts"].items():
        totals = result["reference_labels"]
        donors = result["cells_by_donor"]
        ages = result["cells_by_age"]
        assert set(ages) <= {"18m", "21m", "24m", "30m"}
        assert donors.keys().isdisjoint(previous["aorta_erythrocyte_counts_by_mouse"])
        assert sum(totals.values()) == sum(donors.values()) == sum(ages.values())
        assert all("erythro" not in name.lower() for name in totals)
        assert result["metrics"]["feature_count"] == 700
        for condition in ("baseline", "expanded"):
            metrics = result["metrics"][condition]
            tp, fp, fn, tn = [metrics[key] for key in BASE]
            assert sum(metrics["extra_calls_by_reference_label"].values()) == fp
            assert tp + fn == totals["pancreatic acinar cell"]
            assert tp + fp + tn + fn == sum(totals.values())
            assert isclose(metrics["precision"], tp / (tp + fp), rel_tol=1e-12)
            assert isclose(metrics["recall"], tp / (tp + fn), rel_tol=1e-12)
            print(f"{assay} {condition}: {tp}/{tp+fp} precision, {tp}/{tp+fn} recall")
