"""Verify prevalence standardization and cohort-by-donor decomposition."""
from fractions import Fraction
from hashlib import sha256
import json
from math import isclose
from pathlib import Path

root = Path(__file__).resolve().parent
result = json.loads((root / "standardized-prevalence-results.json").read_bytes())
for name, expected in result["source_sha256"].items():
    assert sha256((root / name).read_bytes()).hexdigest() == expected
assert len(result["cohorts"]) == 4
for assay, report in result["cohorts"].items():
    for row in report["methods"].values():
        for label, value in row["precision_by_prevalence"].items():
            p = Fraction(label)
            correct = Fraction(row["tp"], row["tp"]+row["fn"]) * p
            incorrect = Fraction(row["fp"], row["fp"]+row["tn"]) * (1-p)
            assert isclose(value, float(correct/(correct+incorrect)), rel_tol=1e-12)
    for key, compared in report["pairwise"].items():
        left, right = key.split("_vs_")
        a, b = (report["methods"][n] for n in (left,right))
        difference = Fraction(a["tp"] * b["fp"] - b["tp"] * a["fp"])
        assert compared["higher_precision_all_common_prevalences"] == (left if difference > 0 else right if difference < 0 else "tie")
donors = json.loads((root / "senis-donor-results.json").read_bytes())["cohorts"]
assert sorted(len(d["cells_by_donor"]) for d in donors.values()) == [4, 8]
facs = {k: v["baseline"]["tp"]-v["expanded"]["tp"]
        for k, v in donors["facs"]["metrics"]["by_donor"].items()}
assert facs["24_60_M"] == sum(facs.values()) == 11 and sum(n != 0 for n in facs.values()) == 1
print("VERIFIED: fixed-prevalence ranking and donor-specific net recall changes")


paired = json.loads((root / "senis-paired-calls.json").read_bytes())
base_donors = json.loads((root / "senis-donor-results.json").read_bytes())
assert paired["input_sha256"] == base_donors["input_sha256"]
expected = {"facs": (0, 11, 1, 4), "droplet": (0, 0, 1, 0)}
keys = ("reference_acinar_gained", "reference_acinar_lost", "other_reference_gained", "other_reference_lost")
for assay, counts in expected.items():
    metrics = paired["cohorts"][assay]["metrics"]
    baseline = base_donors["cohorts"][assay]["metrics"]
    assert {k: v for k, v in metrics.items() if k != "by_donor"} == {k: v for k, v in baseline.items() if k != "by_donor"}
    totals = dict.fromkeys(keys, 0)
    for donor, record in metrics["by_donor"].items():
        pair = record["paired_call_changes"]
        before, after = record["baseline"], record["expanded"]
        assert {"baseline": before, "expanded": after} == baseline["by_donor"][donor]
        assert after["tp"] - before["tp"] == pair[keys[0]] - pair[keys[1]]
        assert after["fp"] - before["fp"] == pair[keys[2]] - pair[keys[3]]
        for key in keys:
            totals[key] += pair[key]
        assert sum(pair["non_acinar_labels_gained"].values()) == pair[keys[2]]
        assert sum(pair["non_acinar_labels_lost"].values()) == pair[keys[3]]
    assert tuple(totals.values()) == counts
facs_pairs = paired["cohorts"]["facs"]["metrics"]
assert facs_pairs["by_donor"]["24_60_M"]["paired_call_changes"]["reference_acinar_lost"] == 11
assert facs_pairs["old_acinar_to_new_erythroid_by_reference_label"]["pancreatic acinar cell"] == 11
print("VERIFIED: individual donor-level acinar calls gained and lost, with no offsetting true positives")
