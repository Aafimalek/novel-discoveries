"""Verify CuCl tensor crossover angles and both fine meshes."""
from hashlib import sha256
import json
from math import cos, isclose, radians
from pathlib import Path

root = Path(__file__).resolve().parent
report = json.loads((root / "cucl-directional-results.json").read_bytes())
assert len(report) == 4
for i, row in enumerate(report):
    for name, expected in row["hashes"].items():
        assert sha256((root / name).read_bytes()).hexdigest() == expected
    basal, axial, cubic = (row[key] for key in ("kappa_wurtzite_basal", "kappa_wurtzite_axial", "kappa_zincblende"))
    assert isclose((2*basal + axial)/3, row["kappa_wurtzite_mean"], rel_tol=1e-12)
    theta = row["crossover_from_hexagonal_axis_degrees"]
    if theta is not None:
        projected = basal + (axial-basal)*cos(radians(theta))**2
        assert isclose(projected, cubic, rel_tol=1e-12)
        assert isclose(row["uniform_direction_wurtzite_wins"], 1-cos(radians(theta)), rel_tol=1e-12)
    else:
        assert row["uniform_direction_wurtzite_wins"] == float(cubic <= basal)
    if i < 2:
        assert basal < row["kappa_wurtzite_mean"] < cubic < axial and 23 < theta < 27
z = json.loads((root / "zincblende-pbesol-23.json").read_bytes())
assert z["temperature_K"] == 300 and z["backend"] == "Rust"
record, = z["results"]
assert record["mesh"] == [23,23,23] and record["natural_isotope_scattering"]
assert isclose(record["trace_mean_w_mk"], 2.277742500068465, rel_tol=1e-12)
w = json.loads((root / "wurtzite-pbesol-23.json").read_bytes())
assert w["temperature_K"] == 300 and w["backend"] == "Rust"
record, = w["results"]
assert record["mesh"] == [23, 23, 14] and record["natural_isotope_scattering"]
assert isclose(record["trace_mean_w_mk"], 1.6994273413612853, rel_tol=1e-12)
fourteen = report[-2]
assert set(fourteen["hashes"]) == {"zincblende-pbesol-23.json", "wurtzite-pbesol-23.json"}
assert isclose(fourteen["zincblende_mean_advantage_percent"], 34.0300, abs_tol=0.0001)
assert isclose(fourteen["wurtzite_axial_advantage_percent"], 1.8665, abs_tol=0.0001)
assert isclose(fourteen["crossover_from_hexagonal_axis_degrees"], 12.3373, abs_tol=0.0001)
fifteen = report[-1]
new = json.loads((root / "wurtzite-pbesol-23x23x15.json").read_bytes())
record, = new["results"]
assert new["input_sha256"] == w["input_sha256"]
for key in ("backend", "calculation", "nac", "temperature_K", "phono3py"):
    assert new[key] == w[key]
assert record["mesh"] == fifteen["mesh_wurtzite"] == [23, 23, 15]
assert record["natural_isotope_scattering"]
assert isclose(record["trace_mean_w_mk"], 1.6625115171889397, rel_tol=1e-12)
axial = record["kappa_w_mk_xx_yy_zz_yz_xz_xy"][2]
assert isclose(axial, fifteen["kappa_wurtzite_axial"], rel_tol=1e-12)
assert fourteen["kappa_zincblende"] == fifteen["kappa_zincblende"]
assert fourteen["kappa_wurtzite_axial"] > fifteen["kappa_zincblende"] > axial
assert fifteen["uniform_direction_wurtzite_wins"] == 0
assert fifteen["crossover_from_hexagonal_axis_degrees"] is None
assert isclose(fifteen["zincblende_mean_advantage_percent"], 37.0061, abs_tol=.0001)
assert isclose(fifteen["wurtzite_axial_advantage_percent"], -.24494, abs_tol=.00001)
print("VERIFIED: changing only axial sampling from 14 to 15 points reverses the axial ordering")
