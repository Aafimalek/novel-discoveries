"""Verify CuCl tensor crossover angles and fine cubic mesh evidence."""
from hashlib import sha256
import json
from math import cos, isclose, radians
from pathlib import Path

root = Path(__file__).resolve().parent
report = json.loads((root / "cucl-directional-results.json").read_bytes())
assert len(report) >= 2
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
print("VERIFIED: CuCl directional crossover and the new cubic conductivity tensor")
