"""Verify the Gaia plate remeasurement and the September-withheld orbit replay."""
from hashlib import file_digest
import json
from math import cos, hypot, isclose, radians
from pathlib import Path


ROOT = Path(__file__).resolve().parent
ARCHIVE = ROOT / "archive-2019"


def load(path):
    return json.loads(path.read_bytes())


def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


results = load(ARCHIVE / "gaia-plate-results.json")
manifest = ARCHIVE / "gaia-dr4-pz4-manifest.json"
assert digest(manifest) == results["gaia_manifest_sha256"]
assert len(load(manifest)) == 4
expected = ((12, .229, 4.52), (13, .247, 5.09), (16, .290, 4.44), (11, .024, 4.10))
for row, (matches, shift, snr) in zip((*results["earlier"], results["september"]), expected, strict=True):
    ids = row["gaia_match_source_ids"]
    assert len(ids) == len(set(ids)) == matches
    ra, dec = row["old_ra_dec_deg"]
    measured = 3600 * hypot((row["ra"] - ra) * cos(radians(dec)), row["dec"] - dec)
    assert isclose(measured, row["difference_arcsec"], abs_tol=1e-11)
    assert isclose(measured, shift, abs_tol=.0005)
    assert isclose(row["candidate_snr"], snr, abs_tol=.006)
    assert 0 < row["plate_loo_rms_arcsec_per_coordinate"] < .07
    flags = results["quality"][row["image"]]
    assert flags["pixels"] == 81 and flags["nonzero_flags"] == 0

assert load(ARCHIVE / "gaia-plate-earlier.json") == results["earlier"]
assert load(ARCHIVE / "gaia-plate-september.json") == results["september"]
refit = load(ARCHIVE / "gaia-plate-orbit-crosscheck.json")
for label, path in (("catalog", ROOT / "mpc-2023-PZ4.json"),
                    ("earlier", ARCHIVE / "gaia-plate-earlier.json"),
                    ("september", ARCHIVE / "gaia-plate-september.json")):
    assert digest(path) == refit["input_sha256"][label]
for name, expected in (("catalog_only_predictions", .38337), ("with_2019_predictions", .10793)):
    last = refit[name][-1]
    assert last["obstime"] == results["september"]["obstime"]
    assert isclose(hypot(*last["observed_minus_predicted_arcsec_xy"]), expected, abs_tol=.00001)
assert all(hypot(*item["withheld_2019"]["observed_minus_predicted_arcsec_xy"]) < .16
           for item in refit["leave_each_2019_night_out"].values())
print("VERIFIED: four independently calibrated DECam positions and the 0.108 arcsecond September prediction check")
