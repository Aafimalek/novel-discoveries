"""Compare cubic CuCl with the directional hexagonal tensor on fine meshes."""
import argparse
from hashlib import sha256
import json
from math import acos, cos, degrees, isclose, radians, sqrt
from pathlib import Path
from statistics import mean


def read(path):
    data = path.read_bytes()
    doc = json.loads(data)
    row, = doc["results"]
    if doc["temperature_K"] != 300 or doc["calculation"] != "RTA with published PBEsol displacements and forces":
        raise ValueError("Expected a 300 K PBEsol RTA tensor")
    if not row["natural_isotope_scattering"]:
        raise ValueError("Expected natural-isotope scattering")
    vals = row["kappa_w_mk_xx_yy_zz_yz_xz_xy"]
    if max(abs(off_diagonal) for off_diagonal in vals[3:]) > 1e-8:
        raise ValueError("Tensor is not diagonal at the stated accuracy")
    return vals[:3], row["mesh"], sha256(data).hexdigest()


def compare(cubic_path, hexagonal_path):
    zb, mesh_zb, digest_zb = read(cubic_path)
    wz, mesh_wz, digest_wz = read(hexagonal_path)
    if not all(isclose(value, zb[0], rel_tol=1e-8) for value in zb) or not isclose(wz[0], wz[1], rel_tol=1e-8):
        raise ValueError("Tensor components fail crystal symmetry")
    level, basal, axial = mean(zb), mean(wz[:2]), wz[2]
    if axial <= basal:
        raise ValueError("The interpretation assumes axial conductivity exceeds basal conductivity")
    crossover = None
    fraction = 1. if level <= basal else 0.
    if basal < level < axial:
        cosine = sqrt((level-basal)/(axial-basal))
        crossover = degrees(acos(cosine))
        fraction = 1-cosine
    result = {"mesh_zincblende": mesh_zb, "mesh_wurtzite": mesh_wz,
              "kappa_zincblende": level, "kappa_wurtzite_basal": basal, "kappa_wurtzite_axial": axial,
              "kappa_wurtzite_mean": mean(wz), "zincblende_mean_advantage_percent": 100*(level/mean(wz)-1),
              "wurtzite_axial_advantage_percent": 100*(axial/level-1),
              "crossover_from_hexagonal_axis_degrees": crossover, "uniform_direction_wurtzite_wins": fraction,
              "hashes": {cubic_path.name: digest_zb, hexagonal_path.name: digest_wz}}
    if crossover is not None:
        assert isclose(basal + (axial-basal)*cos(radians(crossover))**2, level, rel_tol=1e-12)
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path)
    cli.add_argument("--pair", type=Path, nargs=2, action="append", required=True)
    args = cli.parse_args()
    result = [compare(zb, wz) for zb, wz in args.pair]
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    for row in result:
        print(row, flush=True)
