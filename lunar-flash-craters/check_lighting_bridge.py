"""Test extra NAC strips and an intermediate-illumination path to April 2017."""
import argparse
import json
from pathlib import Path

import cv2
import numpy as np

from check_top_locations import local_check
from register_nac_local import match, remap

APRIL = "M1247257683LC.IMG"
SEPTEMBER = "M1323656557LC.IMG"
JULY = "M1412876929LC.IMG"
FEB = "february_2012"
REFERENCE_AFTER = ("M1300154425RC", "M1402336478RC", "M1489079523RC")


def aligned_to(image, transform, target):
    return cv2.warpPerspective(image, transform, target.shape[::-1], flags=cv2.INTER_LINEAR,
                               borderMode=cv2.BORDER_CONSTANT, borderValue=float("nan"))


def measure_pair(images, target, source):
    fit = match(images[target], images[source])
    if fit is None:
        record = {"status": "registration criterion failed"}
    else:
        matrix, diagnostics = fit
        record = {"status": "registered", "matrix": matrix.tolist(), **diagnostics}
    print(target, "<-", source, record, flush=True)
    return (target, source), record


def crop_coverage(image, row):
    x, y = row["x"], row["y"]
    cut = image[y-50:y+51, x-50:x+51]
    dy, dx = np.ogrid[-50:51, -50:51]
    radius2 = dx**2 + dy**2
    coverage = {}
    for region, mask in (("core2", radius2 <= 4), ("core4", radius2 <= 16),
                         ("annulus", (18**2 <= radius2) & (radius2 <= 45**2))):
        values = cut[mask]
        coverage[region] = {"pixels": len(values), "finite": int(np.isfinite(values).sum()),
                            "positive": int((np.isfinite(values) & (values > 0)).sum())}
    return coverage


def check_routes(base, images, pairs, locations):
    report = []
    for route in (("before", JULY), ("before", SEPTEMBER), ("before", JULY, SEPTEMBER),
                  ("before", SEPTEMBER, APRIL), ("before", JULY, SEPTEMBER, APRIL),
                  (FEB, JULY), (FEB, SEPTEMBER), (FEB, JULY, SEPTEMBER),
                  (FEB, SEPTEMBER, APRIL), (FEB, JULY, SEPTEMBER, APRIL)):
        transform = np.eye(3)
        for step in zip(route[:-1], route[1:]):
            fit = pairs[step]
            if fit["status"] != "registered":
                break
            transform = transform @ np.asarray(fit["matrix"])
        else:
            year_frame = aligned_to(images[route[-1]], transform, base)
            crop_set = {"before": images[route[0]], route[-1]: year_frame}
            candidates = []
            for i, row in enumerate(locations, 1):
                candidate = local_check(crop_set, row, i)
                candidate["aperture_coverage_on_global_alignment"] = crop_coverage(year_frame, row)
                candidates.append(candidate)
            report.append({"route": route, "candidate_crops": candidates})
    return report


def render(figure, images, pairs, locations):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    anchor = images[FEB]
    sep_transform = np.asarray(pairs[FEB, SEPTEMBER]["matrix"])
    apr_transform = sep_transform @ np.asarray(pairs[SEPTEMBER, APRIL]["matrix"])
    frames = [
        ("Feb. 2012\nbefore", anchor),
        ("Apr. 2017\n49 days after", aligned_to(images[APRIL], apr_transform, anchor)),
        ("Sep. 2019\nafter", aligned_to(images[SEPTEMBER], sep_transform, anchor)),
        ("July 2022\nafter", aligned_to(images[JULY], np.asarray(pairs[FEB, JULY]["matrix"]), anchor)),
        ("Dec. 2024\nafter", images["M1489079523RC"]),
    ]
    fig, axes = plt.subplots(2, len(frames), figsize=(9.7, 4.05), layout="constrained")
    gray = matplotlib.colormaps["gray"].with_extremes(bad="#b6bbc2")
    for row, candidate in zip(axes, locations):
        x, y = candidate["x"], candidate["y"]
        for index, (axis, (title, image)) in enumerate(zip(row, frames)):
            crop = image[y-40:y+41, x-40:x+41]
            positive = np.isfinite(crop) & (crop > 0)
            if positive.any():
                lo, hi = np.percentile(crop[positive], [1, 99])
                axis.imshow(np.ma.masked_where(~positive, crop), cmap=gray, vmin=lo, vmax=hi,
                            interpolation="nearest")
            label = f"Location {candidate['x']}, {candidate['y']}\n" if index == 0 else ""
            axis.set_title(label + title, fontsize=9)
            axis.axvline(40, ymin=0, ymax=.095, color="#eab000", linewidth=.85)
            axis.axhline(40, xmin=0, xmax=.095, color="#eab000", linewidth=.85)
            axis.set_axis_off()
    fig.savefig(figure, dpi=150)


def run(root, footprints, registered, ranked, output, cached, figure):
    products = json.loads(footprints.read_bytes())["ODEResults"]["Products"]["Product"]
    rows = {p["Product_name"]: p for p in products}
    with np.load(registered) as archive:
        base = archive["before"]
        february = archive["M183589114LC"]
        original_after = {name: archive[name] for name in REFERENCE_AFTER}
    x, y = np.meshgrid(np.arange(-1200, 1201, dtype="float32"), np.arange(1800, -1801, -1, dtype="float32"))
    images = {"before": base, FEB: february, **original_after,
              **{key: remap(root, rows[key], x, y) for key in (APRIL, SEPTEMBER, JULY)}}
    pairs = {}
    if cached is not None:
        for row in json.loads(cached.read_bytes())["pair_tests"]:
            target, source = row.pop("target"), row.pop("source")
            pairs[target, source] = row
    for target, source in (("before", JULY), ("before", SEPTEMBER), (JULY, SEPTEMBER), (SEPTEMBER, APRIL),
                           (FEB, JULY), (FEB, SEPTEMBER)):
        if (target, source) not in pairs:
            edge, record = measure_pair(images, target, source)
            pairs[edge] = record
    locations = json.loads(ranked.read_bytes())["ranked_locations"][:2]
    routes = check_routes(base, images, pairs, locations)
    comparison = [local_check({"before": february, **original_after}, row, i)
                  for i, row in enumerate(locations, 1)]
    result = {"pair_tests": [{"target": t, "source": s, **v} for (t, s), v in pairs.items()],
              "candidate_rechecks": routes, "original_after_against_february": comparison}
    output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"{len(routes)} complete registration paths, {len(comparison)} candidate crops", flush=True)
    if figure:
        render(figure, images, pairs, locations)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("root", "footprints", "registered", "ranked", "output"):
        cli.add_argument(name, type=Path)
    cli.add_argument("--cached-pairs", type=Path)
    cli.add_argument("--figure", type=Path)
    a = cli.parse_args()
    run(a.root, a.footprints, a.registered, a.ranked, a.output, a.cached_pairs, a.figure)
