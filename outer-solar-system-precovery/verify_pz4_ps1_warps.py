"""Verify the Pan-STARRS archive sample and recompute the frozen-track ranks."""
from hashlib import file_digest
import json
from math import isclose
from pathlib import Path


ROOT = Path(__file__).resolve().parent
archive = ROOT / "archive-ps1"
report = json.loads((archive / "ps1-track-results.json").read_bytes())
manifest = json.loads((archive / "ps1-warp-manifest.json").read_bytes())
paths = {"catalog": ROOT / "mpc-2023-PZ4.json", "manifest": archive / "ps1-warp-manifest.json",
         "orbit_fit": ROOT / "archive-2019/decam-2019-orbit-crosscheck.json"}
for name, path in paths.items():
    with path.open("rb") as stream:
        assert file_digest(stream, "sha256").hexdigest() == report["inputs"][name]
with (ROOT / "orbit-inputs/station-F51.json").open("rb") as stream:
    assert file_digest(stream, "sha256").hexdigest() == report["station_sha256"]
by_file = {row["file"]: row for row in manifest}
assert len(by_file) == report["matched_cutouts"] == 52
for name, widths in report["analyses"].items():
    assert set(widths) == {"1.0", "1.3", "1.6"}
    for width, data in widths.items():
        exposures = [by_file[file]["exposure"] for file in data["used_cutouts"]]
        assert len(exposures) == len(set(exposures))
        assert len(exposures) == data["all_filters"]["exposures"]
        for band_set in ("all_filters", "gri"):
            row = data[band_set]
            assert row["nights"] == len(row["night_target_scores"])
            assert len(row["control_scores"]) == len(row["median_night_controls"]) == row["controls"]
            assert sum(value >= row["target"] for value in row["control_scores"]) == row["at_or_above_target"]
            assert sum(value >= row["median_night_target"] for value in row["median_night_controls"]) == row["median_controls_at_or_above_target"]
    main = widths["1.3"]["all_filters"]
    expected = {"catalog_only": (10, 19, 26, .122213), "catalog_plus_three_2019": (9, 61, 8, -.935859)}[name]
    assert (main["nights"], main["at_or_above_target"], main["median_controls_at_or_above_target"]) == expected[:3]
    assert isclose(main["target"], expected[3], abs_tol=1e-6)
print("VERIFIED: 52 pinned Pan-STARRS cutouts and control ranks for both frozen orbits")
