"""Check pinned astrometry, archived FITS provenance, and withheld-epoch results."""
from hashlib import sha256
import json
from math import hypot, isclose
from pathlib import Path


ROOT = Path(__file__).resolve().parent
ARCHIVE = ROOT / "archive-2019"


def read(path):
    return json.loads(path.read_bytes())


def distance(forecast):
    return hypot(*forecast["observed_minus_predicted_arcsec_xy"])


if __name__ == "__main__":
    paths = {
        "catalog": ROOT / "mpc-2023-PZ4.json",
        "earlier": ARCHIVE / "decam-2019-candidate-astrometry.json",
        "september": ROOT / "september-astrometry-final.json",
    }
    astrometry = read(paths["earlier"])
    orbit = read(ARCHIVE / "decam-2019-orbit-crosscheck.json")
    manifest = read(ARCHIVE / "pz4-fits-inputs.json")
    assert len(astrometry) == 3 and len(manifest) == 9
    assert len({row["obstime"][:10] for row in astrometry}) == 3
    assert orbit["input_sha256"] == {key: sha256(path.read_bytes()).hexdigest()
                                     for key, path in paths.items()}
    found_hashes = {row[key] for row in astrometry
                    for key in ("science_sha256", "static_sha256", "mask_sha256")}
    assert found_hashes == {row["sha256"] for row in manifest}
    assert all(row["stn"] == "W84" and row["quality_flags"] == {"0": 81}
               and 4.0 < row["fitted_snr"] < 5.1 and abs(row["static_reference_fixed_score"]) < 1
               and abs(row["catalog_minus_header_time_sec"]) < 1 for row in astrometry)
    base = orbit["catalog_only_predictions"][-1]
    extended = orbit["with_2019_predictions"][-1]
    assert base["obstime"] == extended["obstime"] == read(paths["september"])["obstime"]
    assert isclose(distance(base), .403, abs_tol=.0005)
    assert isclose(distance(extended), .172, abs_tol=.0005)
    omitted = orbit["leave_each_2019_night_out"]
    assert set(omitted) == {row["obstime"] for row in astrometry}
    assert all(0 < distance(result["withheld_2019"]) < .31 for result in omitted.values())
    assert isclose(orbit["arc_if_earliest_candidate_adopted_days"], 2248.0602, abs_tol=.001)
    flux = read(ARCHIVE / "decam-2019-september-forced-flux.json")
    assert flux["input_sha256"]["orbit"] == sha256(
        (ARCHIVE / "decam-2019-orbit-crosscheck.json").read_bytes()
    ).hexdigest()
    for kind, manifest, filename in (
        ("science", ROOT / "pz4-fits-inputs.json", "pz4-c4d_220915_043646_ooi_i_v1-neighbor.fits"),
        ("reference", ROOT / "orbit-inputs" / "pz4-fits-inputs.json", "september-dr10-wide.fits"),
    ):
        pinned, = [row["sha256"] for row in read(manifest) if row["file"] == filename]
        assert flux["input_sha256"][kind] == pinned
    assert flux["local_noise_stamps"] == 116
    for key, rounded in (("catalog_only_predictions", 2.96), ("with_2019_predictions", 3.80)):
        result = flux["solutions"][key]
        assert result["fixed_ra_dec_deg"] == orbit[key][-1]["prediction_ra_dec_deg"]
        derived = (result["fixed_amplitude"] - flux["sky_median"]) / flux["sky_mad_scale"]
        assert isclose(derived, result["fixed_snr"], rel_tol=1e-12)
        assert isclose(derived, rounded, abs_tol=.005)
    print("Verified three 2019 candidates and the withheld September 2022 distance: 0.403 to 0.172 arcsec")
