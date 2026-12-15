"""Check the brightness excess against a local Gaia DR3 comparison sample."""

import numpy as np

from check import IDS, ROOT, read, verify


def main():
    verify()
    control = [r for r in read(ROOT / "control.csv") if r["source_id"] not in IDS]
    assert len({r["source_id"] for r in control}) == len(control) == 64
    color, M = np.array(
        [
            [
                float(r["bp_rp"]),
                float(r["phot_g_mean_mag"]) + 5 * np.log10(float(r["parallax"]) / 100),
            ]
            for r in control
        ]
    ).T
    a, b = np.triu_indices(len(M), 1)
    slope = np.median((M[a] - M[b]) / (color[a] - color[b]))
    print("controls", len(M), "median pair slope", round(slope, 3))
    sky = {r["source_id"]: r for r in read(ROOT / "dr4-source.csv")}
    for n in (3, 4):
        rows = {r["source_id"]: r for r in read(ROOT / f"dr{n}-source.csv")}
        for i in IDS:
            c = float(rows[i]["bp_rp"])
            mag = float(rows[i]["phot_g_mean_mag"]) + 5 * np.log10(
                float(sky[i]["parallax"]) / 100
            )
            use = abs(color - c) < 0.1
            nearby = M[use] - slope * (color[use] - c)
            excess = np.median(nearby) - mag
            print(
                "DR",
                n,
                i,
                "M_G",
                round(mag, 3),
                "matched",
                len(nearby),
                "median",
                round(np.median(nearby), 3),
                "excess",
                round(excess, 3),
                "as bright",
                sum(nearby <= mag),
            )
            assert excess > 0.45
    print("PASS: both sources are bright at their colors in both Gaia releases.")


if __name__ == "__main__":
    main()
