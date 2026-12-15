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
        ["disentangle.py", folder],
        ["controls.py"],
        ["colors.py"],
        ["field.py"],
    ]:
        subprocess.run([sys.executable, "-B", *args], check=True)
    for tag in "AB":
        for label, tol in [("model", 0.05), ("folds", 0.05), ("separated", 0.0005)]:
            name = f"{tag}-{label}.csv"
            old, new = [
                np.loadtxt(f, delimiter=",", skiprows=1)
                for f in (name, Path(folder) / name)
            ]
            assert np.isfinite(new).all()
            np.testing.assert_allclose(new, old, atol=tol, rtol=0)
            if label == "folds":
                np.testing.assert_allclose(new[:, :4], old[:, :4], atol=0.0002, rtol=0)
                if tag == "A":
                    assert new[:, 3].sum() < new[:, 2].sum()
                else:
                    assert new[:, 3].sum() < new[:, 4].sum() < new[:, 0].sum()
    print("PASS: six separation products reproduced, including the stationary control.")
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
