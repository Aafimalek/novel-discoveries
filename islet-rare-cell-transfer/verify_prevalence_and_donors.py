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
