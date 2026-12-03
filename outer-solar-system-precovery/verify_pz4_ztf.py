"""Verify the ZTF archive selection, input hashes, and the fixed-track control ranks."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from math import hypot, isclose, log10
from pathlib import Path
from statistics import mean, median

ROOT = Path(__file__).resolve().parent
ARCHIVE = ROOT/"archive-ztf"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def verify(raw_dir):
    evidence = json.loads((ARCHIVE/"results.json").read_bytes())
    table = ARCHIVE/"ztf-most-2022.tbl"
    assert digest(table) == evidence["most_archive_sha256"]
    assert digest(ROOT/"mpc-2023-PZ4.json") == evidence["mpc_sha256"]
    assert digest(ROOT/"archive-2019"/"gaia-plate-orbit-crosscheck.json") == evidence["orbit_fit_sha256"]
    assert digest(ARCHIVE/"station-I41.json") == evidence["station_sha256"]
    rows = table.read_text(encoding="ascii").splitlines()
    header = next(s for s in rows if s.startswith("|"))
    boundaries = [i for i, char in enumerate(header) if char == "|"]
    slices = [slice(left+1, right) for left, right in zip(boundaries, boundaries[1:])]
    names = [header[column].strip() for column in slices]
    catalog = set()
    for line in rows:
        if line.startswith(("|", "\\")):
            continue
        data = {name: line[column].strip() for name, column in zip(names, slices, strict=True)}
        stamp = data["filefracday"]
        band = data["filtercode"]
        key = (f"ztf_{stamp}_{int(data['field']):06d}_{band}"
               f"_c{int(data['ccdid']):02d}_{data['imgtypecode']}_q{data['qid']}.fits")
        catalog.add((key, stamp, band))
    assert Counter(band for _, _, band in catalog) == evidence["most_count_by_filter"]
    assert len(catalog) == 215
    assert evidence["most_september_15_count"] == sum(d.startswith("20220915") for _, d, _ in catalog) == 0
    inputs = evidence["exposures"]+evidence["rejected"]
    assert len(inputs) == evidence["downloaded_count"] == 59
    assert len(evidence["exposures"]) == 54
    assert len({row["file"] for row in inputs}) == len(inputs)
    assert {row["file"] for row in inputs} <= {p[0] for p in catalog}
    assert "2022-09-16" in {row["utc"][:10] for row in evidence["exposures"]}
    if raw_dir:
        for row in inputs:
            assert digest(raw_dir/row["file"]) == row["sha256"], row["file"]
    offsets = evidence["target_and_control_offsets_arcsec"]
    assert offsets[0] == [0, 0] and len(offsets) == 113
    assert all(0 < hypot(*xy) <= 30 for xy in offsets[1:])
    for band, ranks in evidence["summary"].items():
        night_scores = evidence["night_scores"][band]
        usable = [row for row in evidence["exposures"] if row["band"] == band]
        limits = [row["header_maglim"] for row in usable]
        assert all(18 < limit < 22 for limit in limits)
        depth = evidence["header_depth_benchmark"][band]
        assert isclose(depth["median_single_image_maglim"], median(limits), abs_tol=1e-12)
        assert isclose(depth["ideal_science_stack_maglim"],
                       23+1.25*log10(sum(10**(.8*(limit-23)) for limit in limits)), abs_tol=1e-12)
        by_date = {row["utc"][:10] for row in usable}
        assert set(night_scores) == by_date
        vectors = [night_scores[day] for day in sorted(by_date)]
        for date in by_date:
            assert isclose(night_scores[date][0], mean(r["score"] for r in usable if r["utc"][:10] == date),
                           rel_tol=0, abs_tol=1e-12)
        for label, values in (("all", vectors), ("odd_nights", vectors[::2]), ("even_nights", vectors[1::2])):
            result = ranks[label]
            means = [mean(column) for column in zip(*values, strict=True)]
            controls = means[1:]
            control_center = median(controls)
            control_noise = 1.4826*median(abs(c-control_center) for c in controls)
            assert result["night_count"] == len(values)
            assert result["control_count"] == len(controls) == 112
            assert result["controls_at_or_above_target"] == sum(c >= means[0] for c in controls)
            assert isclose(result["target_robust_z"], (means[0]-control_center)/control_noise, abs_tol=1e-12)
            assert result["target_robust_z"] < 1.3
    print("VERIFIED: 215 MOST entries, 59 retrieved ZTF cutouts, nine fixed-track comparisons, and header depths")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cutouts", type=Path)
    verify(parser.parse_args().cutouts)
