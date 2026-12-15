"""Verify pinned files, then reproduce the numerical results in a temporary directory."""

import hashlib
import os
import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np

if __debug__ is False:
    raise SystemExit("Run with assertions enabled")
os.environ["OPENBLAS_NUM_THREADS"] = "1"
for manifest in ("SHA256SUMS", "data.sha256"):
    entries = Path(manifest).read_text(encoding="utf-8").splitlines()
    for line in entries:
        digest, filename = line.split("  ")
        if hashlib.sha256(Path(filename).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Checksum mismatch for {filename}")
    print(f"{manifest} verified ({len(entries)} files)", flush=True)

with tempfile.TemporaryDirectory() as folder:
    destination = Path(folder) / "velocities.csv"
    for args in [
        ["check.py"],
        ["spectra.py", str(destination)],
        ["stress.py"],
        ["archives.py"],
        ["photometry.py"],
        ["velocity_audit.py"],
        ["mass_test.py"],
    ]:
        subprocess.run([sys.executable, "-B", *args], check=True)
    reference, actual = [
        np.loadtxt(f, delimiter=",", skiprows=1)
        for f in ("velocities.csv", destination)
    ]
    assert reference.shape == actual.shape == (24, 12)
    np.testing.assert_allclose(actual, reference, rtol=0, atol=0.005)
    for j in (3, 6, 9):
        scores = np.sqrt(np.mean(actual[:, j + 1 : j + 3] ** 2, axis=0))
        assert (scores[1] < scores[0]) == (j != 3)
    print("PASS: all 24 velocity rows and the three prediction comparisons reproduced.")
