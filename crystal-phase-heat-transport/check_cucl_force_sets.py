"""Check the CuCl ranking on two meshes and two published sets of forces."""
import json
from math import isclose
from pathlib import Path


HERE = Path(__file__).resolve().parent
PHASES = ("zincblende", "wurtzite")


def load(name):
    return json.loads((HERE / name).read_bytes())


def trace(phase, functional, tier, provenance):
    pbe_files = {
        ("zincblende", 13): "zincblende-pbe-rust.json",
        ("zincblende", 17): "zincblende-pbe-rust.json",
        ("wurtzite", 13): "wurtzite-pbe-rust-13.json",
        ("wurtzite", 17): "wurtzite-17x17x10-natural-repeat.json",
    }
    name = pbe_files[phase, tier] if functional == "PBE" else f"{phase}-pbesol-{tier}.json"
    inp = load(name)
    assert inp["phase"] == phase and inp["nac"] and inp["temperature_K"] == 300
    assert inp["phono3py"] == "4.13.0" and inp["backend"] == "Rust"
    if functional == "PBEsol":
        assert inp["backend"] == "Rust"
        assert inp["input_sha256"] == provenance[phase]["yaml_sha256"]
        assert inp["calculation"] == "RTA with published PBEsol displacements and forces"
    axial = tier if phase == "zincblende" else {13: 8, 17: 10, 21: 13}[tier]
    row, = [r for r in inp["results"] if r["mesh"] == [tier, tier, axial]
            and r["natural_isotope_scattering"]]
    assert row["sampled_modes_below_minus_0_05_thz"] == 0
    diag = row["kappa_w_mk_xx_yy_zz_yz_xz_xy"][:3]
    assert all(x > 0.0 for x in diag)
    assert isclose(sum(diag) / 3, row["trace_mean_w_mk"], rel_tol=1e-12)
    return row["trace_mean_w_mk"]


if __name__ == "__main__":
    inputs = load("cucl-pbesol-inputs.json")
    for tier in (13, 17):
        pbe, pbesol = ([trace(p, xc, tier, inputs) for p in PHASES]
                       for xc in ("PBE", "PBEsol"))
        assert pbe[0] > pbe[1] and pbesol[1] > pbesol[0], "Expected reversed phase rankings"
        for xc, values in (("PBE", pbe), ("PBEsol", pbesol)):
            print(f"{tier:2d} {xc:6s} zincblende {values[0]:.6f} wurtzite {values[1]:.6f}"
                  f" W/(m K); W/Z {values[1]/values[0]:.4f}")

    fine = [trace(phase, "PBEsol", 21, inputs) for phase in PHASES]
    assert fine[0] > fine[1], "Expected zincblende to overtake wurtzite on the finest PBEsol mesh"
    assert isclose(fine[1] / fine[0], .7896, abs_tol=.00005)
    print(f"21 PBEsol zincblende {fine[0]:.6f} wurtzite {fine[1]:.6f} W/(m K); W/Z {fine[1]/fine[0]:.4f}")
