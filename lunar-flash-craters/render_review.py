"""Make inspection panels for ranked surface-change locations."""
import argparse
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import Normalize
import numpy as np

KEYS = {"M183589114LC": "Feb 2012", "before": "Mar 2012", "M1300154425RC": "Dec 2018",
        "M1402336478RC": "Mar 2022", "M1489079523RC": "Dec 2024"}


def render(data, ranked, output, start, end):
    with np.load(data) as source:
        images = [source[name] for name in KEYS]
    selected = json.loads(ranked.read_bytes())["ranked_locations"][start:end]
    fig, axes = plt.subplots(len(selected), 6, figsize=(12.5, 2.04 * len(selected)), squeeze=False,
                             layout="constrained")
    for ix, (choice, row) in enumerate(zip(selected, axes), start=start + 1):
        x, y = choice["x"], choice["y"]
        slices = (slice(y - 30, y + 31), slice(x - 30, x + 31))
        patches = [a[slices] for a in images]
        for axis, patch, label in zip(row, patches, KEYS.values()):
            if np.isfinite(patch).any():
                p_lo, p_hi = np.nanpercentile(patch, [2, 98])
                axis.imshow(patch, cmap="gray", interpolation="nearest", vmin=p_lo, vmax=p_hi)
            axis.set_title(f"{label} | #{ix}", fontsize=8)
        _, before, _, a, b = patches
        first = a / before
        next_ = b / before
        score = np.minimum(first / np.nanmedian(first), next_ / np.nanmedian(next_))
        row[-1].imshow(score, cmap="coolwarm", norm=Normalize(.8, 1.2), interpolation="nearest")
        row[-1].set_title(f"Shared ratio | {x}, {y}", fontsize=8)
        for axis in row:
            axis.set_axis_off()
            axis.axvline(30, ymin=0, ymax=.09, color="yellow", linewidth=.7)
            axis.axhline(30, xmin=0, xmax=.09, color="yellow", linewidth=.7)
    fig.savefig(output, dpi=150)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("data", type=Path)
    cli.add_argument("ranked", type=Path)
    cli.add_argument("output", type=Path)
    cli.add_argument("start", type=int)
    cli.add_argument("end", type=int)
    a = cli.parse_args()
    render(a.data, a.ranked, a.output, a.start, a.end)
