"""Verify the chronological orbit validation from the observed residual vectors."""
from hashlib import sha256
import json
from math import hypot, isclose, sqrt
from pathlib import Path
from statistics import mean

root = Path(__file__).resolve().parent
data = json.loads((root / "archive-2019/pz4-2025-holdout-results.json").read_bytes())
paths = {"catalog": "mpc-2023-PZ4.json", "catalog_refresh": "mpc-2023-PZ4.json",
         "earlier": "archive-2019/decam-2019-candidate-astrometry.json",
         "september": "september-astrometry-final.json"}
for key, path in paths.items():
    assert sha256((root / path).read_bytes()).hexdigest() == data["sha256"][key]
assert data["catalog_count"] == 21 and data["training_count"] == 8 and data["holdout_count"] == 13
assert len(data["holdout_nights"]) == 6 and sum(data["holdout_nights"].values()) == 13
expected = {"catalog_2023_2024": 2.5010, "with_2022": .6962, "with_2019": .3791, "with_all_candidates": .2741}
for name, value in expected.items():
    rows = data["fits"][name]["forecast"]
    assert len(rows) == 13
    rms = sqrt(mean(hypot(*r["observed_minus_predicted_arcsec_xy"])**2 for r in rows))
    assert isclose(rms, data["fits"][name]["rms_arcsec"], abs_tol=1e-12)
    assert isclose(rms, value, abs_tol=.0001)
print("VERIFIED: 2025 holdout of 13 catalog positions on six nights under four orbit fits")
