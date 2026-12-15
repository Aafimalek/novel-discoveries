"""Offline spectral replay. Optional --build reads the hash-pinned HDF5 cache."""

import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

from catalog import load, sha, spectral_sample, write_csv
from spectra import contrast, measure

DATA = Path("data")
PRODUCT = DATA / "endpoint_channels.npz"


def build(cache, pairs, hashes):
    arrays = {}
    for p in pairs:
        name = p.event + ".h5"
        assert sha(cache / name) == hashes[name]
        measure(cache / name, p, arrays)
    np.savez_compressed(PRODUCT, **arrays)


def from_channels(p, arrays):
    channels = arrays[p.event + "_channels"]
    assert np.all(np.diff(channels) > 0)
    values = {}
    for label in ("full", "short", "long"):
        ends = arrays[p.event + "_" + label]
        assert ends.shape == (len(channels), 2)
        values[label] = round(contrast(ends), 5)
        if label == "full":
            values["early_bins"], values["late_bins"] = arrays[p.event + "_bins"]
            values["early_sum"], values["late_sum"] = ends.sum(axis=0).round(5)
            for k in (0, 1):
                values[f"parity{k}"] = round(contrast(ends[channels % 2 == k]), 5)
    return dict(
        event=p.event,
        source=p.source,
        shift_mhz=round(p.shift, 5),
        good_channels=len(channels),
        **values,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--build", type=Path)
    args = parser.parse_args()
    hashes = {
        row.split()[1]: row.split()[0]
        for row in Path("inputs.sha256").read_text().splitlines()
    }
    for name in ["cat.csv", "nrt.csv"]:
        assert sha(DATA / name) == hashes[name]
    pairs = list(spectral_sample(load(DATA / "cat.csv")))
    assert len(pairs) == 112
    if args.build:
        build(args.build, pairs, hashes)
    with np.load(PRODUCT, allow_pickle=False) as arrays:
        rows = [from_channels(p, arrays) for p in pairs]
    with TemporaryDirectory() as folder:
        path = Path(folder) / "spectra.csv"
        write_csv(path, rows)
        assert path.read_bytes() == Path("results/spectra.csv").read_bytes()
    print(
        "PASS: all 112 spectral rows reproduced byte for byte from the archived channel sums."
    )
