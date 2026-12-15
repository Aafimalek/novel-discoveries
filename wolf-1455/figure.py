"""Plot the out-of-group velocity errors with only the short cycle fitted."""

import csv
from math import sqrt
from pathlib import Path

with Path("velocities.csv").open(encoding="ascii") as f:
    rows = list(csv.DictReader(f))
svg = [
    '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1050 485" font-family="Arial,sans-serif" fill="#142f47">',
    "<title>Wolf 1455 B velocity residuals grouped by measurement method</title>",
    '<rect width="1050" height="485" fill="#fafbfc"/>',
]


def text(x, y, s, size=15, weight=400, anchor="middle"):
    svg.append(
        f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-size="{size}" font-weight="{weight}">{s}</text>'
    )


def line(x, y, u, v, color="#d5dfe7"):
    svg.append(f'<path d="M{x} {y}L{u} {v}" stroke="{color}"/>')


def rms(k):
    return sqrt(sum(float(r[k]) ** 2 for r in rows) / len(rows))


text(
    30,
    37,
    "Wolf 1455 B   /   What remains after fitting the 2.81-day cycle?",
    25,
    700,
    "start",
)
text(
    30,
    68,
    "Each point is a held-out velocity error (km/s). The fitted slow orbit enters only in the second RMS value.",
    17,
    400,
    "start",
)
for i, (key, label, color) in enumerate(
    [
        ("archive", "Published velocities", "#a6482a"),
        ("other", "Outside the calcium lines", "#006c79"),
        ("cores", "Bright calcium cores", "#3457ac"),
    ]
):
    left = 66 + i * 328
    mid = left + 143
    text(mid, 113, label, 19, 700)
    for tick in [-20, -10, 0, 10]:
        y = 238 - 7 * tick
        line(left, y, left + 286, y, "#8298a5" if tick == 0 else "#d5dfe7")
        if not i:
            text(left - 10, y + 5, tick, 14, 400, "end")
    for tick in [-3, -2, -1, 0, 1]:
        x = left + 185 + tick * 50
        line(x, 133, x, 384)
        text(x, 401, tick, 14)
    for r in rows:
        x = left + 185 + float(r["template"]) * 50
        y = 238 - 7 * float(r[key + "_fast_error"])
        svg.append(
            f'<circle cx="{x:.2f}" cy="{y:.2f}" r="5.6" fill="{color}" fill-opacity=".78" stroke="white"/>'
        )
    text(
        mid,
        434,
        f"RMS   {rms(key + '_fast_error'):.2f} → {rms(key + '_both_error'):.2f} km/s",
        17,
        700,
    )
text(
    525,
    469,
    "Velocity predicted from the 548-day sky orbit (km/s, one of two possible signs)",
    17,
)
svg.append("</svg>")
Path("comparison.svg").write_text("\n".join(svg) + "\n", encoding="utf-8", newline="\n")
