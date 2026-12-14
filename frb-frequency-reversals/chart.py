"""Make the endpoint-rate chart from the checked event table. No plotting dependencies."""
import csv
import math
from pathlib import Path


def render(table):
    with table.open(encoding="utf-8") as f:
        rows = [p for p in csv.DictReader(f) if p["source"] == "FRB20220912A"
                and p["excluded"] == "False"]
    def rate(p):
        return (float(p["last_mhz"])-float(p["first_mhz"])) / float(p["gap_ms"])
    rows.sort(key=lambda p: -abs(rate(p)))
    def y(v):
        return 160 - 70 * math.log10(v)
    svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="960" height="374" viewBox="0 0 960 374">',
           '<title>FRB 20220912A. The 25 fastest endpoint shifts all fall in frequency.</title>',
           '<rect width="960" height="374" fill="#fff"/>',
           '<g font-family="DejaVu Sans, sans-serif" fill="#182538">',
           '<text x="28" y="34" font-size="21" font-weight="bold">FRB 20220912A</text>',
           '<text x="245" y="34" font-size="15">Absolute rate of change (MHz/ms)</text>',
           '<text x="695" y="34" fill="#006889" font-size="15">Falling (41)</text>',
           '<text x="813" y="34" fill="#a43c11" font-size="15">Rising (15)</text>',
           '<rect x="76" y="48" width="380" height="228" fill="#ecf6fa"/>']
    for v in [30, 10, 3, 1, .3, .1, .03]:
        svg.append(f'<path d="M76 {y(v):.2f}H930" stroke="#cdd8e2"/>')
        svg.append(f'<text x="64" y="{y(v)+4:.2f}" text-anchor="end" font-size="13">{v}</text>')
    for i, r in enumerate(rows):
        x = 84 + 15.2*i
        v = rate(r)
        svg.append(f'<g transform="translate({x:.2f} {y(abs(v)):.2f})">')
        svg.append(f'<title>{r["event"]} {v:+.3f} MHz/ms</title>')
        svg.append('<path d="M-6 4L0 -6L6 4Z" fill="#b43f10"/>' if v>0 else
                   '<path d="M-6 -4L0 6L6 -4Z" fill="#006889"/>')
        svg.append('</g>')
        if i+1 in (1, 10, 20, 25, 30, 40, 50, 56):
            svg.append(f'<text x="{x:.1f}" y="299" text-anchor="middle" font-size="13">{i+1}</text>')
    svg += ['<text x="100" y="216" font-size="17" fill="#006889">25 fastest shifts</text>',
            '<text x="100" y="240" font-size="15" fill="#006889">All fell in frequency</text>',
            '<text x="500" y="327" text-anchor="middle" font-size="15">Burst rank from fastest to slowest</text>',
            '<text x="28" y="359" font-size="12">CHIME/FRB Catalog 2   /   First to last fitted peak per event   /   Logarithmic vertical axis</text>',
            '</g></svg>']
    return "\n".join(svg)+"\n"


if __name__ == "__main__":
    Path("rates.svg").write_text(render(Path("results/events.csv")), encoding="utf8", newline="\n")
