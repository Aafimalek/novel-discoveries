"""Independently check input masks, reported extrema, and optional full model replay."""
import argparse
import csv
from hashlib import sha256
import json
from math import hypot, isclose, sqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def load(path):
    return json.loads(path.read_bytes())


def check_tree(saved, replay):
    if isinstance(saved, dict):
        assert saved.keys() == replay.keys()
        for key in saved:
            check_tree(saved[key], replay[key])
    elif isinstance(saved, list):
        assert len(saved) == len(replay)
        for a, b in zip(saved, replay, strict=True):
            check_tree(a, b)
    elif isinstance(saved, float):
        assert isclose(saved, replay, rel_tol=1e-6, abs_tol=1e-5), (saved, replay)
    else:
        assert saved == replay, (saved, replay)


def rms(residual):
    return sqrt(sum(x*x for x in residual)/len(residual))


def verify(sources, replay):
    for manifest in (ROOT/"SHA256SUMS.txt").read_text(encoding="ascii").splitlines():
        digest, name = manifest.split("  ", 1)
        assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    data = ROOT/"data"
    epochs = load(data/"sources.json")
    masks = load(data/"nss-masks.json")
    catalogs = load(data/"dr4-catalog.json")
    result = load(ROOT/"results.json")
    assert len(result["stars"]) == 2
    for name, counts in {"hd111232": (766, 86, 503, 60), "hd175167": (1211, 137, 844, 102)}.items():
        ccd, visits, nss_ccd, nss_visits = counts
        model = result["stars"][name]
        assert model["source_id"] == epochs[name]["source_id"]
        with (data/f"{name}.csv").open(encoding="ascii", newline="") as raw:
            rows = list(csv.DictReader(raw))
        assert len(rows) == model["ccd_count"] == ccd
        assert len({r["transit_id"] for r in rows}) == model["visit_count"] == visits
        chosen = masks[name]["accepted_visits"]
        assert len(chosen) == nss_visits and sum(map(len, chosen.values())) == nss_ccd
        assert (epochs[name]["transits_marked_blended"], epochs[name]["transits_marked_multipeak"]) == (0, 0)
        orbital = [m for m in catalogs[name]["NssTwoBodyOrbit"]["rows"] if m["solution_type"] == "Orbital"]
        assert len(orbital) == 1 and orbital[0]["astrometric_n_good_obs_al"] == nss_ccd
        assert sha256((data/f"{name}.csv").read_bytes()).hexdigest() == epochs[name]["fit_csv_sha256"]
        for comparison in model["early_predict"].values():
            cut = result["early_cut_bjd_tdb"]
            for row in comparison.values():
                early = [r for t, r in zip(model["visit_bjd"], row["residual_mas"], strict=True) if t <= cut]
                late = [r for t, r in zip(model["visit_bjd"], row["residual_mas"], strict=True) if t > cut]
                assert len(early) == row["training"]["visits"] and len(late) == row["held_out"]["visits"]
                assert isclose(rms(early), row["training"]["rms_mas"], abs_tol=1e-12)
                assert isclose(rms(late), row["held_out"]["rms_mas"], abs_tol=1e-12)
        if name == "hd111232":
            for fit in model["nss_mask_holdout"].values():
                assert fit["held_out_ccds"] == sum(r["transit_id"] not in chosen for r in rows) == 228
                assert fit["agis_and_nss_training_ccds"] == sum(
                    int(r["ccd_index"]) in chosen.get(r["transit_id"], []) for r in rows
                ) == 503
                for hypothesis in ("orbit_only", "orbit_and_curvature"):
                    estimate = fit[hypothesis]
                    assert estimate["training"]["visits"] == 60 and estimate["held_out"]["visits"] == 26
                    assert isclose(rms(estimate["held_out_residual_mas"]), estimate["held_out"]["rms_mas"],
                                   abs_tol=1e-12)
                assert fit["orbit_and_curvature"]["held_out"]["rms_mas"] < .062
                assert .095 < fit["orbit_only"]["held_out"]["rms_mas"] < .105
    print("VERIFIED: 1,977 selected CCD measurements, both mission masks and held-out residuals")

    principal = result["stars"]["hd111232"]
    catalog = catalogs["hd111232"]
    assert isclose(catalog["NssTwoBodyOrbit"]["rows"][0]["period"], 1295.612, abs_tol=.001)
    alternative, = catalog["NssMultipleOrbits"]["rows"]
    assert alternative["solution_type"] == "OrbitalAlternativeAcceleration"
    assert isclose(alternative["period"], 1137.588, abs_tol=.001)
    fits = principal["free_orbits"]
    assert isclose(fits["False"]["period_days"], 1270.80, abs_tol=.03)
    assert isclose(fits["True"]["period_days"], 1162.11, abs_tol=.03)
    for fit in principal["curvature"].values():
        accel = fit["models"]["orbit_and_curvature"]["coefficients"][6:8]
        assert .128 < hypot(*accel) < .132
        for block in fit["wild_sign_test"].values():
            assert block["delta_chi2"] > 130
            assert block["tail"] == 1/(result["bootstrap_trials"]+1)
    ccd_fits = principal["ccd_fit_0.025"]
    assert isclose(ccd_fits["orbit_and_curvature"]["coefficients"][6], -.11567, abs_tol=1e-5)
    assert ccd_fits["orbit_only"]["chi2"]-ccd_fits["orbit_and_curvature"]["chi2"] > 220
    outside = principal["outer_forecast"]["fits"]
    assert outside["published_median_outer"]["rms_mas"] > .20
    assert outside["opposite_node"]["rms_mas"] > .16
    assert outside["no_outer"]["rms_mas"] < .105
    assert isclose(outside["free_orientation_and_scale"]["node_deg"], 64.3354, abs_tol=.001)
    assert isclose(outside["free_orientation_and_scale"]["scale"], .61509, abs_tol=1e-5)
    assert hypot(*outside["constant_acceleration"]["perspective_mas_yr2_east_north"]) < .001
    test = result["stars"]["hd175167"]["early_predict"]["0.025"]
    assert test["earlier_gaia"]["training"]["visits"] == 71 and test["earlier_gaia"]["held_out"]["visits"] == 66
    assert isclose(test["earlier_gaia"]["held_out"]["rms_mas"], .28274, abs_tol=1e-5)
    assert isclose(test["alternate"]["held_out"]["rms_mas"], .10730, abs_tol=1e-5)
    print("VERIFIED: acceleration, the test of the published outer orbit, and the HD 175167 forecast")

    if sources:
        for name in epochs:
            assert (sources/f"{name}.csv").read_bytes() == (data/f"{name}.csv").read_bytes(), name
        a, b = (load(p/"nss-masks.json") for p in (sources, data))
        for name in a:
            assert a[name]["accepted_visits"] == b[name]["accepted_visits"], name
        print("VERIFIED: both epoch snapshots and NSS masks match a fresh extraction")
    if replay:
        check_tree(result, load(replay))
        print("VERIFIED: the entire Gaia epoch fit reproduces the recorded numerical evidence")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extraction", type=Path)
    parser.add_argument("--replay", type=Path)
    args = parser.parse_args()
    verify(args.extraction, args.replay)
