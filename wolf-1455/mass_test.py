"""Test whether A's orbit by itself establishes a stellar companion."""

import numpy as np
from astropy.constants import M_jup, M_sun
from scipy.interpolate import CubicSpline

from check import IDS, ROOT, astrometry, fit, project, read, rv, verify
from spectra import CA, EPOCH, WAVE, C, flux, highpass
from stress import floor_mass
from velocity_audit import GRID, learn, normalized


def main():
    verify()
    cat = read(ROOT / "nss_masses.csv")
    rows = {(r["source_id"], r["combination_method"]): r for r in cat}
    assert len(rows) == len(cat) == 3
    a = rows[IDS[0], "ORBITAL_M1"]
    b = rows[IDS[1], "SB1_M1"]
    outer = rows[IDS[1], "ORBITAL_M1"]
    assert outer["m1_ref"] == "MultipleLower"
    limit = 80 * (M_jup / M_sun).value
    print(f"80 Jupiter mass reference = {limit:.6f} solar")
    for label, r in [("A", a), ("B inner", b), ("B outer", outer)]:
        print(
            label,
            r["m1_ref"],
            "catalog lower and upper fields",
            r["m2_lower"],
            r["m2_upper"] or "absent",
        )
    print("A lowmass_candidate_hrd_proba", a["lowmass_candidate_hrd_proba"])
    assert float(a["m2_lower"]) < limit < float(a["m2_upper"])
    assert min(float(b["m2_lower"]), float(outer["m2_lower"])) > limit
    for name in [
        "galbox",
        "galmainspectable",
        "galmainstartable",
        "rvs_two_body_orbit",
    ]:
        assert read(ROOT / (name + ".csv")) == []
    print(
        "No GALAH DR4 matches by ID or spectrum box. No Gaia rvs_two_body_orbit rows."
    )

    orbit = fit(astrometry("A"))
    (p, _, _), _, k = orbit
    t, v, _ = rv("A")
    z, K, axes = project(orbit, t - EPOCH)
    f = (axes[0] / k[4]) ** 3 / (p / 365.25) ** 2
    print(f"A fitted photocenter function {f:.7f} solar, unit velocity K={K:.3f} km/s")
    for col in ["m1_lower", "m1", "m1_upper"]:
        m = float(a[col])
        dark = floor_mass(f, m)
        threshold = K * ((limit**3 / (m + limit) ** 2) / f) ** (1 / 3)
        print(
            f"A assumed primary {m:.4f}: dark companion {dark:.5f} solar, K at reference mass {threshold:.3f} km/s"
        )

    g = np.cumsum(np.r_[0, np.diff(t) > 1])
    near = np.min(abs(WAVE[:, None] - CA), axis=1)
    band = (WAVE > 846.6) & (WAVE < 869.5)
    spec = CubicSpline(WAVE, highpass(flux("A"), 5), axis=1)
    for name, mask in [
        ("catalog", None),
        ("full", band),
        ("outside Ca", band & (near > 0.6)),
        ("Ca", near < 0.35),
    ]:
        bank = None
        if mask is not None:
            bank = normalized(spec(WAVE[None, mask] * (1 + GRID[:, None] / C)))

        def amplitude(keep, templates=bank):
            y = v if templates is None else learn(templates, g, keep)
            return K * abs(np.polyfit(z[keep], y[keep], 1)[0])

        amp = amplitude(np.ones(len(t), bool))
        jack = np.array([amplitude(g != i) for i in np.unique(g)])
        mass = floor_mass(f * (amp / K) ** 3, float(a["m1"]))
        # Same orientation of photocenter and primary, light fraction below mass fraction.
        beta = mass / (mass + float(a["m1"])) * (1 - K / amp)
        print(
            f"{name}: K={amp:.3f}, omit-group range {jack.min():.3f}..{jack.max():.3f} km/s, implied mass if primary traced {mass:.4f} solar, implied G light fraction {beta:.4f}"
        )
    print(
        "PASS: the catalog treats B hierarchically. A's catalog bounds straddle 80 Jupiter masses."
    )


if __name__ == "__main__":
    main()
