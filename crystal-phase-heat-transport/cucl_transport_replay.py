"""Recalculate CuCl relaxation-time conductivity from matching published force data."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from time import monotonic

import numpy as np
import phono3py

GRIDS = {
    "zincblende": ((9, 9, 9), (13, 13, 13), (17, 17, 17)),
    "wurtzite": ((9, 9, 6), (13, 13, 8), (17, 17, 10)),
}


def record(path, phase, output, meshes, isotopes, force_set="PBE"):
    records = []
    digest = sha256(path.read_bytes()).hexdigest()
    started = monotonic()
    instance = phono3py.load(path, is_nac=True, log_level=0, lang="Rust")
    print(f"{phase}: {len(instance.primitive)} primitive atoms, force data loaded", flush=True)
    for mesh in meshes:
        instance.mesh_numbers = mesh
        instance.init_phph_interaction()
        for include_isotopes in isotopes:
            instance.run_thermal_conductivity(
                temperatures=[300], is_isotope=include_isotopes, is_LBTE=False
            )
            kappa = np.asarray(instance.thermal_conductivity.kappa).squeeze()
            if kappa.shape != (6,) or not np.isfinite(kappa).all():
                raise RuntimeError("Unexpected conductivity tensor")
            frequencies, _, _ = instance.get_phonon_data()
            examined = frequencies[np.isfinite(frequencies)]
            data = {
                "mesh": mesh, "natural_isotope_scattering": include_isotopes,
                "kappa_w_mk_xx_yy_zz_yz_xz_xy": kappa.tolist(),
                "trace_mean_w_mk": float(np.mean(kappa[:3])),
                "sampled_modes_below_minus_0_05_thz": int((examined < -0.05).sum()),
                "sampled_modes": int(examined.size),
            }
            records.append(data)
            print(phase, data, f"elapsed {monotonic()-started:.1f}s", flush=True)
            output.write_text(json.dumps({
                "phase": phase, "phono3py": phono3py.__version__, "temperature_K": 300,
                "nac": True, "input_sha256": digest, "primitive_atoms": len(instance.primitive),
                "backend": instance.lang,
                "calculation": f"RTA with published {force_set} displacements and forces",
                "results": records,
            }, sort_keys=True, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("phase", choices=GRIDS)
    p.add_argument("input", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--limit", type=int, choices=(1, 2, 3), default=3)
    p.add_argument("--mesh", type=int, nargs=3, metavar=("NX", "NY", "NZ"))
    p.add_argument("--isotopes", choices=("both", "natural", "none"), default="both")
    p.add_argument("--force-set", choices=("PBE", "PBEsol"), default="PBE")
    a = p.parse_args()
    if a.mesh and min(a.mesh) < 1:
        p.error("mesh dimensions must be positive")
    meshes = [a.mesh] if a.mesh else GRIDS[a.phase][:a.limit]
    isotopes = {"both": (False, True), "natural": (True,), "none": (False,)}[a.isotopes]
    record(a.input, a.phase, a.output, meshes, isotopes, a.force_set)
