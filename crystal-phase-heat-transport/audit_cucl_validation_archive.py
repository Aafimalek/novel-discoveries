"""Identify the CuCl phase represented by the released higher-order calculation inputs."""
import argparse
import hashlib
import json
from pathlib import Path
import tarfile

import numpy as np
import spglib


def audit(path):
    snapshots = {}
    with tarfile.open(path,"r:gz") as archive:
        for entry in sorted(archive.getmembers(),key=lambda member:member.name):
            if not entry.isfile() or not entry.name.endswith("/infile.ucposcar"):
                continue
            with archive.extractfile(entry) as src:
                lines = src.read().decode("ascii").splitlines()
            lattice = float(lines[1])*np.array([line.split() for line in lines[2:5]],dtype=float)
            species = lines[5].split()
            count = [int(value) for value in lines[6].split()]
            if species!=["Cu","Cl"] or not lines[7].strip().lower().startswith("direct"):
                raise ValueError(f"Unexpected POSCAR design in {entry.name}")
            coords = np.array([line.split()[:3] for line in lines[8:8+sum(count)]],dtype=float)
            numbers = np.repeat([29,17],count)
            symmetry = spglib.get_symmetry_dataset((lattice,coords,numbers),symprec=1e-5)
            if symmetry is None:
                raise ValueError(f"Symmetry assignment failed for {entry.name}")
            snapshots[entry.name] = {
                "lattice_scale_angstrom":float(lines[1]),"primitive_atoms":sum(count),
                "space_group":int(symmetry.number),"international":symmetry.international,
                "volume_per_atom_angstrom3":float(abs(np.linalg.det(lattice))/sum(count)),
            }
    if len(snapshots)!=2:
        raise ValueError("Expected the two published 300 K structure inputs")
    with path.open("rb") as stream:
        sha = hashlib.file_digest(stream,"sha256").hexdigest()
    return {"archive_sha256":sha,"spglib_version":spglib.__version__,"cells":snapshots}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("archive",type=Path)
    p.add_argument("output",type=Path)
    args=p.parse_args()
    result=audit(args.archive)
    args.output.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n",encoding="utf-8")
    for name,cell in result["cells"].items():
        print(name,cell["space_group"],cell["international"],cell["volume_per_atom_angstrom3"])
