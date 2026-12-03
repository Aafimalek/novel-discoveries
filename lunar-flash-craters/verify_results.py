"""Verify the pinned artifacts, registration checks and retained candidate measurements."""
from hashlib import sha256
import json
from math import hypot, isclose
from pathlib import Path

ROOT = Path(__file__).resolve().parent
for line in (ROOT / "SHA256SUMS.txt").read_text().splitlines():
    expected, name = line.split("  ", 1)
    assert sha256((ROOT / name).read_bytes()).hexdigest() == expected, name

registration = json.loads((ROOT / "five-image-registration.json").read_bytes())["alignment"]
assert set(registration) == {"M183589114LC.IMG", "M1300154425RC.IMG",
                             "M1402336478RC.IMG", "M1489079523RC.IMG"}
assert min(x["inliers"] for x in registration.values()) == 62
assert 0.46 < registration["M1402336478RC.IMG"]["inlier_median_pixel"] < 0.47
assert 0.91 < registration["M1489079523RC.IMG"]["inlier_median_pixel"] < 0.92
screen = json.loads((ROOT / "registered-search.json").read_bytes())
height, width = screen["shape"]
assert screen["screened_pixels"] < screen["common_valid_pixels"] == 6653207
assert isclose(screen["screened_pixels"] / 1e6, 5.376, abs_tol=.0005)
for scale in screen["control"].values():
    assert scale["target_max"] > 2 * scale["off_target_max"]
locations = screen["ranked_locations"]
assert len(locations) == 25
for i, row in enumerate(locations):
    assert 0 <= row["x"] < width and 0 <= row["y"] < height
    assert row["score"] == min(row["score_2022"], row["score_2024"])
    assert all(hypot(row["x"]-prev["x"], row["y"]-prev["y"]) >= 40 for prev in locations[:i])

checks = json.loads((ROOT / "local-feature-checks.json").read_bytes())
assert len(checks) == 10
for row, ranked in zip(checks, locations):
    assert (row["x"], row["y"]) == (ranked["x"], ranked["y"])
products = ("M183589114LC", "M1300154425RC", "M1402336478RC", "M1489079523RC")
for row, expected in zip(checks[:2], ((1.98, 5.84, 6.08, 6.81), (.17, 3.37, 3.36, 3.32))):
    crops = row["registered_crops"]
    for product, value in zip(products, expected):
        assert isclose(crops[product]["core_delta_percent"][0], value, abs_tol=.005)
    assert min(crops[p]["core_delta_percent"][0] for p in products[1:]) > crops[products[0]]["core_delta_percent"][0]
early = json.loads((ROOT / "april-2017-registration.json").read_bytes())
assert early["product"] == "M1247257683LC.IMG" and early["archive_incidence_deg"] == 89.3
assert early["date"].startswith("2017-04-19") and early["alignment"] is None
print("VERIFIED: artifact hashes, four registrations, known impact control, and two repeated brightness candidates")

bridge = json.loads((ROOT / "lighting-bridge-reviewed.json").read_bytes())
pairs = {(row["target"], row["source"]): row for row in bridge["pair_tests"]}
april = "M1247257683LC.IMG"
september = "M1323656557LC.IMG"
july = "M1412876929LC.IMG"
assert pairs[september, april]["inliers"] == 447
assert .95 < pairs[september, april]["inlier_median_pixel"] < .96
paths = [path for path in bridge["candidate_rechecks"] if path["route"][-1] == april]
assert len(paths) == 2
for path in paths:
    first, second = path["candidate_crops"]
    assert first["aperture_coverage_on_global_alignment"]["core2"]["finite"] == 0
    assert second["aperture_coverage_on_global_alignment"]["core2"]["positive"] == 13
    inner, middle, _ = second["registered_crops"][april]["core_delta_percent"]
    assert 4 < inner < 6 and -13 < middle < -10
for name in (july, september):
    path = next(p for p in bridge["candidate_rechecks"] if p["route"] == ["february_2012", name])
    assert all(c["registered_crops"][name]["core_delta_percent"][0] < 0 for c in path["candidate_crops"])
for candidate in bridge["original_after_against_february"]:
    after = candidate["registered_crops"]
    assert all(row["core_delta_percent"][0] > 0 for key, row in after.items() if key != "before")
print("VERIFIED: two separate April alignment paths, aperture coverage, and the illumination-dependent sign reversal")

companion = json.loads((ROOT / "april-companion-final.json").read_bytes())
assert len(companion["start_times"]) == 2
assert set(companion["start_times"].values()) == {"2017-04-19T16:13:36.433000Z"}
seam, = [entry["match"] for entry in companion["edge_matches"] if entry["match"] is not None]
assert seam["inliers"] == 797 and .24 < seam["inlier_median_pixel"] < .26
for example in seam["projected_right_samples_lines"]:
    assert example[0][0] < -280 and example[1][0] < -1250
for example in companion["projected_left_samples_lines"]:
    assert example[0][1] < 0 < example[1][1]
print("VERIFIED: April companion detectors started together, and neither candidate falls inside the right strip")

coverage = json.loads((ROOT / "flash-region-pair-ranking.json").read_bytes())
assert sha256((ROOT / "flash-region-pds-footprints.json").read_bytes()).hexdigest() == coverage["source_sha256"]
assert len(coverage["records"]["before"]) == 45 and len(coverage["records"]["after"]) == 80
assert isclose(coverage["areas_km2"]["similar_lighting_and_viewing"], 552.235, abs_tol=.0005)
assert isclose(coverage["areas_km2"]["within_one_year_each_side"], 136.31, abs_tol=.001)
assert not any(p["within_one_year_each_side"] for p in coverage["ranked_similar_pairs"])
outer = json.loads((ROOT / "outer-pair-shadow-results.json").read_bytes())
assert outer["image_pair"] == coverage["ranked_similar_pairs"][0]
assert outer["registration"]["inliers"] == 53
assert len(outer["candidates"]) == len(outer["sunlit_candidates"]) == 10
assert outer["original_candidates_remaining_after_shadow_mask"] == 0
assert isclose(outer["screened_px"] * outer["pixel_spacing_m"]**2 / 1e6, 5.351, abs_tol=.001)
assert isclose(outer["sunlit_screened_px"] * outer["pixel_spacing_m"]**2 / 1e6, .78642, abs_tol=.00001)
print("VERIFIED: lunar archive-pair areas and the shadow-masked outer pixel search")

manifest = json.loads((ROOT / "additional-outer-pair-inputs.json").read_bytes())
for entry in manifest:
    assert entry["url"].rsplit("/", 1)[-1].lower() == entry["file"].lower()
    assert len(entry["sha256"]) == 64
assert {row["file"] for row in manifest if row["file"].endswith(".IMG")} == {
    "M1215485335LC.IMG", "M1394109545RC.IMG", "M193017601RC.IMG",
}
wide = json.loads((ROOT / "wide-outer-pair-results.json").read_bytes())
assert wide["image_pair"] == coverage["ranked_similar_pairs"][1]
assert wide["registration"]["inliers"] == 8043
assert isclose(wide["registration"]["inlier_median_pixel"], 1.07055, abs_tol=.00001)
assert len(wide["candidates"]) == len(wide["sunlit_candidates"]) == 10
assert wide["original_candidates_remaining_after_shadow_mask"] == 0
assert isclose(wide["screened_px"] * wide["pixel_spacing_m"]**2 / 1e6, 15.756, abs_tol=.001)
assert isclose(wide["sunlit_screened_px"] * wide["pixel_spacing_m"]**2 / 1e6, 1.65363, abs_tol=.00001)
close_lighting = json.loads((ROOT / "close-lighting-pair-results.json").read_bytes())
assert close_lighting["image_pair"] == coverage["ranked_similar_pairs"][4]
assert close_lighting["registration"] is None and "candidates" not in close_lighting
print("VERIFIED: wider lunar pixel search and the unregistered closest-lighting pair")


broad_pair = coverage["ranked_similar_pairs"][8]
expected_broad = {"": (0, 5798), "--11200": (-11200, 9211), "--5600": (-5600, 8737),
                  "-5600": (5600, 266), "-11200": (11200, 0)}
screen_area = sunlit_area = 0.
for tag, (offset, inliers) in expected_broad.items():
    tile = json.loads((ROOT / f"broad-pair-rank9{tag}.json").read_bytes())
    assert tile["image_pair"] == broad_pair and tile.get("north_offset_m", 0) == offset
    if inliers == 0:
        assert tile["registration"] is None and "candidates" not in tile
        continue
    assert tile["registration"]["inliers"] == inliers
    assert len(tile["candidates"]) == len(tile["sunlit_candidates"]) == 10
    assert tile["original_candidates_remaining_after_shadow_mask"] == 0
    unit_area = tile["pixel_spacing_m"] ** 2 / 1e6
    screen_area += tile["screened_px"] * unit_area
    sunlit_area += tile["sunlit_screened_px"] * unit_area
assert isclose(screen_area, 50.6340405, abs_tol=1e-8)
assert isclose(sunlit_area, 9.138879, abs_tol=1e-8)
print("VERIFIED: four registered lunar tiles, 50.634 square kilometers screened, and one failed northern registration")


local = json.loads((ROOT / "north-peak-recheck.json").read_bytes())
assert local["broad_tile_sha256"] == sha256((ROOT / "broad-pair-rank9-5600.json").read_bytes()).hexdigest()
assert local["half_width_m"] == 1600
lon, lat = local["location_lon_lat_deg"]
assert isclose(lon, -9.49405, abs_tol=.000005) and isclose(lat, -10.23650, abs_tol=.000005)
source = {row["file"]: row["sha256"] for row in json.loads((ROOT / "north-peak-inputs.json").read_bytes())}
for name in ("M104577112LC.IMG", "M183589114RC.IMG"):
    candidate = local["images"][name]
    assert candidate["image_sha256"] == source[name]
    assert candidate["label_sha256"] == source[name.replace(".IMG", ".xml").lower()]
    assert candidate["scale_m_px"] < 1.01 and candidate["registration"] is None
registration = local["images"]["M1394109545RC.IMG"]["registration"]
assert registration["inliers"] == 653 and isclose(registration["inlier_median_pixel"], 1.20771, abs_tol=.00001)
print("VERIFIED: local northern comparison and both unsuccessful sharper pre-flash registrations")


expanded = ROOT / "expanded-pair-review"
products = json.loads((expanded / "new-inputs.json").read_bytes())
assert {row["file"] for row in products} == {"m1452749371lc.xml", "M1452749371LC.IMG"}
for row in products:
    assert len(row["sha256"]) == 64 and row["url"].rsplit("/", 1)[1].lower() == row["file"].lower()
new_tiles = [
    ("center", 11, {-11200: 0, -5600: 4851, 0: 4752, 5600: 4639, 11200: 0},
     42.79665375, 19.408221),
    ("matched", 17, {-16800: 0, -11200: 0, -5600: 5059, 0: 8647, 5600: 7838, 11200: 6615},
     36.699282, 11.06048475),
]
for label, rank, offsets, expected_screen, expected_sunlit in new_tiles:
    mapped = coverage["ranked_similar_pairs"][rank-1]
    screened = sunlit = 0
    for offset, count in offsets.items():
        stem = expanded / f"flash-{label}-rank{rank}-{offset}"
        tile = json.loads(stem.with_suffix(".json").read_bytes())
        assert tile["image_pair"] == mapped
        assert tile.get("north_offset_m", 0) == offset and tile["pixel_spacing_m"] == 1.5
        if count:
            assert tile["registration"]["inliers"] == count
            assert len(tile["sunlit_candidates"]) == 10
            assert tile["sunlit_screened_px"] <= tile["screened_px"] <= tile["common_px"]
            assert stem.with_suffix(".png").read_bytes().startswith(b"\x89PNG\r\n\x1a\n")
            screened += tile["screened_px"]
            sunlit += tile["sunlit_screened_px"]
        else:
            assert tile["registration"] is None and "screened_px" not in tile
            if rank == 17:
                assert tile["reason"] == "Empty approximate footprint"
    assert isclose(screened*2.25e-6, expected_screen, abs_tol=1e-10)
    assert isclose(sunlit*2.25e-6, expected_sunlit, abs_tol=1e-10)
print("VERIFIED: seven additional registered lunar tiles, four failed bounds, and both per-pair pixel areas")
