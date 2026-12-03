"""Check the CuCl tensor comparison when only the hexagonal axial mesh changes."""
import json
from math import isclose
from pathlib import Path


ROOT = Path(__file__).resolve().parent


def read(name):
    return json.loads((ROOT / name).read_bytes())


def tensor(name, phase, mesh, inputs):
    record = read(name)
    assert record["phase"] == phase and record["input_sha256"] == inputs[phase]["yaml_sha256"]
    assert record["phono3py"] == "4.13.0" and record["backend"] == "Rust"
    assert record["nac"] and record["temperature_K"] == 300
    assert record["calculation"] == "RTA with published PBEsol displacements and forces"
    row, = [value for value in record["results"] if value["mesh"] == mesh]
    assert row["natural_isotope_scattering"] and row["sampled_modes_below_minus_0_05_thz"] == 0
    xx, yy, zz = row["kappa_w_mk_xx_yy_zz_yz_xz_xy"][:3]
    assert min(xx, yy, zz) > 0 and isclose(xx, yy, rel_tol=1e-12)
    mean = (xx + yy + zz) / 3
    assert isclose(mean, row["trace_mean_w_mk"], rel_tol=1e-12)
    return mean, zz


def main():
    inputs = read("cucl-pbesol-inputs.json")
    z_mean, z_zz = tensor("zincblende-pbesol-21.json", "zincblende", [21, 21, 21], inputs)
    assert isclose(z_mean, z_zz, rel_tol=1e-12)
    for nz, filename in ((12, "wurtzite-pbesol-21x21x12.json"), (13, "wurtzite-pbesol-21.json")):
        mean, zz = tensor(filename, "wurtzite", [21, 21, nz], inputs)
        assert mean < z_mean < zz
        expected = {12: (0.7815, 1.0701), 13: (0.7896, 1.0883)}[nz]
        assert isclose(mean / z_mean, expected[0], abs_tol=.00005)
        assert isclose(zz / z_zz, expected[1], abs_tol=.00005)
        print(f"21×21×{nz}: zincblende/wurtzite trace {z_mean:.6f}/{mean:.6f}; "
              f"c-axis {z_zz:.6f}/{zz:.6f}; W/Z ratios {mean/z_mean:.6f}, {zz/z_zz:.6f}")


if __name__ == "__main__":
    main()
