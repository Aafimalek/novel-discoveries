"""Verify the archived fit rows, published ephemeris scores and artifact hashes."""
from collections import Counter
from hashlib import sha256
import json
from math import cos, hypot, isclose, radians
from pathlib import Path
from xml.etree import ElementTree
from statistics import mean, median

from check_new_harps import comparison, night_means

ROOT = Path(__file__).resolve().parent
for line in (ROOT / "SHA256SUMS.txt").read_text().splitlines():
    expected, name = line.split("  ", 1)
    assert sha256((ROOT / name).read_bytes()).hexdigest() == expected, name

fits = json.loads((ROOT / "limb-darkened-results.json").read_bytes())
published = json.loads((ROOT / "published-forecast-results.json").read_bytes())
training = {2, 28, 29, 69, 96}
test = {103, 105, 106}
counts = Counter((r["cadence"], r["sector"] in test) for r in fits["times"])
assert counts[120, False] == 78 and counts[120, True] == 42 and counts[20, True] == 43
index = {(r["cadence"], r["epoch"]): r for r in fits["times"]}
assert len(index) == len(fits["times"])
expected = {120: (42, 9.51, 37.60, 38.04), 20: (43, 20.31, 39.99, 40.51)}
for cadence, (n, control, light_time_rms, decay_rms) in expected.items():
    stats = fits["comparisons"][str(cadence)]
    control_rows = stats["published_96_residuals"]
    assert len(control_rows) == stats["published_96_count"] == 15
    assert isclose(mean(v*v for v in control_rows)**.5, control, abs_tol=.005)
    for model, rms in (("light_time", light_time_rms), ("decay", decay_rms)):
        record = published[model]["heldout"][str(cadence)]
        rows = record["rows"]
        assert len(rows) == record["all"]["count"] == n
        assert {r["sector"] for r in rows} == test
        assert isclose(mean(r["residual_seconds"]**2 for r in rows)**.5, rms, abs_tol=.005)
        assert all(index[cadence, r["epoch"]]["sector"] == r["sector"] for r in rows)
    assert all(r["sector"] in training | test for r in fits["times"])
light, decay = [published[model]["heldout"]["120"]["rows"] for model in ("light_time", "decay")]
assert [r["epoch"] for r in light] == [r["epoch"] for r in decay]
gap = [abs(a["residual_seconds"] - b["residual_seconds"]) for a, b in zip(light, decay)]
assert isclose(median(gap), 1.85, abs_tol=.005) and isclose(max(gap), 3.12, abs_tol=.005)
diffs = fits["fast_minus_slow_holdout_seconds"]
assert len(diffs) == 42 and isclose(median(abs(d) for d in diffs), 14.04, abs_tol=.005)
print("VERIFIED: artifact hashes, 15 published reference times, 42/43 held-out fits, and both published forecasts")

harps = json.loads((ROOT / "new-harps-results.json").read_bytes())
assert len(harps["measurements"]) == 15
assert [row["exposures"] for row in harps["night_means"]] == [3, 3, 3, 6]
nights = night_means(harps["measurements"], 237.6)
for expected_night, observed_night in zip(harps["night_means"], nights):
    assert expected_night.keys() == observed_night.keys()
    for key, value in expected_night.items():
        assert isclose(observed_night[key], value, rel_tol=0, abs_tol=1e-8)
fit = comparison(nights, 14)
assert isclose(fit["observed_first_to_last_change_m_s"], -10.13, abs_tol=.005)
assert isclose(fit["predicted_first_to_last_change_m_s"], 17.84, abs_tol=.005)
assert isclose(fit["drift_m_s_per_year"], -10.0, abs_tol=.05)
joint = json.loads((ROOT / "joint-shape-results.json").read_bytes())["phase_readings"]
for readings in joint.values():
    for cadence, (n, _, _, _) in expected.items():
        models = readings[str(cadence)]
        for model in models.values():
            rows = model["test_residual_seconds"]
            assert len(rows) == n
            assert isclose(mean(v*v for v in rows)**.5, model["test_rms_seconds"])
        assert models["offset_period"]["test_rms_seconds"] < models["offset_period_curvature"]["test_rms_seconds"]
print("VERIFIED: 15 HARPS measurements, four night means, and both 2026 light-time shape comparisons")

followup = json.loads((ROOT / "decay-gaia-scale-results.json").read_bytes())
assert followup["distance_pc"] == 267.206
for name, path in (("distance", "wasp4-exoplanet-archive-parallax.csv"), ("timings", "limb-darkened-results.json")):
    assert sha256((ROOT / path).read_bytes()).hexdigest() == followup["sha256"][name]
for block in followup["phase_readings"].values():
    fit = block["all_120s"]
    assert fit["rows"] == 120 and len(block["leave_one_sector_out"]) == 8
    assert abs(fit["drift_ms_per_year"]) < fit["formal_error_ms_per_year"]
    assert isclose(block["idealized_astrometry"]["minimum_sky_semimajor_axis_mas"], .33885, abs_tol=.00001)
    assert all(row["detrended_rms_mas"] < .04 for row in block["idealized_astrometry"]["examples_by_inclination_degrees"].values())
print("VERIFIED: free transit curvature and the expected Gaia scale for both outer phases")


gaia = json.loads((ROOT / "gaia-dr4-summary.json").read_bytes())
gaia_inputs = json.loads((ROOT / "gaia-dr4-inputs.json").read_bytes())
sid = "6535499658122055552"
assert gaia["reference_source_id"] == sid
assert {e["catalog"] for e in gaia_inputs} == set(gaia["catalogs"])
for entry in gaia_inputs:
    catalog = gaia["catalogs"][entry["catalog"]]
    assert entry["url"].endswith("/region=B11/sector_001/" + entry["file"])
    assert len(entry["sha256"]) == 64
    assert int(catalog["source_id_min"]) <= int(sid) <= int(catalog["source_id_max"])
    assert catalog["partition_rows"] > 0
source, = gaia["catalogs"]["GaiaSource"]["matches"]
assert source["source_id"] == sid and source["designation"] == "Gaia DR4 " + sid
assert gaia["catalogs"]["NssAccelerationAstro"]["matches"] == []
assert gaia["catalogs"]["NssTwoBodyOrbit"]["matches"] == []
ra, dec = gaia["reference_position_deg"]
years = source["ref_epoch"] - gaia["reference_epoch"]
offset_ra = (source["ra"] - years * source["pmra"] / (3_600_000 * cos(radians(dec)))) - ra
offset_dec = (source["dec"] - years * source["pmdec"] / 3_600_000) - dec
offset = 3600 * hypot(offset_ra * cos(radians(dec)), offset_dec)
assert isclose(offset, gaia["offset_arcsec_at_common_epoch"], abs_tol=1e-9) and offset < .002
assert source["astrometric_n_good_obs_al"] == 1018 and source["astrometric_matched_transits"] == 116
assert isclose(source["parallax"], 3.63417, abs_tol=0.000005)
assert isclose(source["parallax_error"], .00611, abs_tol=0.000005)
assert isclose(source["ruwe"], .991, abs_tol=.0005)
assert isclose(1000 / source["parallax"], 275.17, abs_tol=.005)
projected_au = followup["phase_readings"]["edge_on_conjunction"]["idealized_astrometry"]["minimum_projected_stellar_axis_au"]
assert isclose(projected_au * source["parallax"], .329, abs_tol=.0005)
print("VERIFIED: Gaia DR4 source match, both non-single-star table queries, and updated reflex scale")


flags, = gaia["catalogs"]["AllSourceFlags"]["matches"]
assert flags["source_id"] == sid and flags["has_epoch_astrometry"] is True
assert flags["has_epoch_photometry"] is True and flags["has_epoch_rv"] is True
assert flags["non_single_star"] == 0
assert gaia["catalogs"]["AllSourceFlags"]["partition_rows"] == 3292550
print("VERIFIED: the published Gaia DR4 flags explicitly mark WASP-4 as having epoch astrometry")


release_lookup = ElementTree.parse(ROOT / "gaia-aip-datalink-response.vot")
votable = {"v": "http://www.ivoa.net/xml/VOTable/v1.3"}
assert release_lookup.find(".//v:TABLEDATA", votable) is not None
assert release_lookup.findall(".//v:TABLEDATA/v:TR", votable) == []
print("VERIFIED: the saved AIP lookup is a valid DataLink table with zero rows")


epochs = json.loads((ROOT / "gaia-epoch-fit-results.json").read_bytes())
assert epochs["source_id"] == sid and len(epochs["input_sha256"]) == 64
assert len(epochs["observations_sha256"]) == 64
assert (epochs["ccds_all"], epochs["visits_all"]) == (1210, 121)
assert epochs["ccds_used"] == source["astrometric_n_good_obs_al"]
assert epochs["visits_used"] == source["astrometric_matched_transits"]
assert isclose(epochs["projected_semimajor_mas"], projected_au*source["parallax"], abs_tol=1e-12)
assert epochs["data_dates_tcb"][0].startswith("2014-10-19")
assert epochs["data_dates_tcb"][1].startswith("2019-12-20")
expected = {"5p_independent": (3.43135, .28045), "6p_floor_0.00": (3.25040, .30120),
            "6p_floor_0.03": (1.43358, .31828), "6p_floor_0.06": (.53649, .32756)}
assert set(epochs["fits"]) == set(expected)
for name, (delta, probability) in expected.items():
    fit = epochs["fits"][name]
    assert len(fit["phase_readings"]) == 2
    assert isclose(fit["max_delta_chi2"], delta, abs_tol=1e-5)
    assert isclose(fit["max_statistic_signflip_p"], probability, abs_tol=1e-5)
    assert isclose(fit["injected_amplitude_difference"], 1, abs_tol=1e-10)
    for choices in fit["phase_readings"].values():
        for inc in (10, 170):
            assert next(row for row in choices if row["inclination_deg"] == inc)["best_delta_chi2"] < -58
solution = epochs["fits"]["6p_floor_0.00"]["parameters"]
for estimate, field in zip(solution[2:], ("parallax", "pmra", "pmdec")):
    assert isclose(estimate, source[field], abs_tol=2e-5, rel_tol=0)
print("VERIFIED: Gaia DR4 counts, catalog reconstruction, reflex-orbit fit metrics and noise sensitivities")

if __name__ == "__main__":
    import sys

    def compare_replay(saved, replay):
        if isinstance(saved, dict):
            assert set(saved) == set(replay)
            for key in saved:
                compare_replay(saved[key], replay[key])
        elif isinstance(saved, list):
            assert len(saved) == len(replay)
            for left, right in zip(saved, replay):
                compare_replay(left, right)
        elif isinstance(saved, float):
            assert isclose(saved, replay, abs_tol=1e-8, rel_tol=1e-8)
        else:
            assert saved == replay

    if len(sys.argv) > 1:
        replay = json.loads(Path(sys.argv[1]).read_bytes())
        # The archive generates FITS metadata on request. The selected measurements must match.
        ignored = "input_sha256"
        compare_replay({k: v for k, v in epochs.items() if k != ignored},
                       {k: v for k, v in replay.items() if k != ignored})
        print("VERIFIED: full replay matches the pinned Gaia epoch fit")
