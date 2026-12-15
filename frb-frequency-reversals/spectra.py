"""Measure endpoint spectral order from Stokes I. No model intensities or fitted frequencies."""
import json
from pathlib import Path
import sys

import h5py
import numpy as np

from catalog import FAV, load, write_csv, spectral_sample
from speed import speed


def contrast(ends):
    # Sum the oriented areas of all pairs of channel vectors, low to high.
    a, b = ends.T
    return float(np.sum(np.cumsum(a)*b - np.cumsum(b)*a))


def measure(path, p, export=None):
    with h5py.File(path) as h:
        assert h.attrs["tns_name"] == p.event and h.attrs["is_dedispersed"]
        times = h["index_map/times"][:]
        freqs = h["index_map/freqs"][:]
        params = json.loads(h.attrs["burst_parameters_json"])
        assert np.all(np.diff(freqs) > 0)
        assert len(params["arrival_time"]) == p.components
        idx = np.argsort(params["arrival_time"])[[0, -1]]
        centers = np.array(params["arrival_time"])[idx]
        widths = np.array(params["burst_width"])[idx]
        gap = centers[1]-centers[0]
        assert abs(1000*gap-p.gap_ms) < 0.02, p.event
        keep = h["good_freq"][:] & h["flag"][:].all(axis=1)
        data = h["data"][:][keep].astype(np.float64)
    assert np.isfinite(data).all() and keep.sum() > 0
    values = {}
    for scale, label in ((1.5, "full"), (1, "short"), (2, "long")):
        half = np.minimum(np.maximum(scale*widths, 0.001), 0.49*gap)
        gates = np.abs(times[None, :]-centers[:, None]) <= half[:, None]
        assert gates.any(axis=1).all() and not np.any(gates[0] & gates[1]), p.event
        ends = np.column_stack([data[:, g].sum(axis=1) for g in gates])
        if export is not None:
            export[p.event + "_" + label] = ends
            if label == "full":
                export[p.event + "_channels"] = np.flatnonzero(keep)
                export[p.event + "_bins"] = gates.sum(axis=1)
        values[label] = round(contrast(ends), 5)
        if label == "full":
            values["early_bins"], values["late_bins"] = gates.sum(axis=1)
            values["early_sum"], values["late_sum"] = ends.sum(axis=0).round(5)
            # Interleaved channels are a robustness check, not separate observations.
            for k in (0, 1):
                values[f"parity{k}"] = round(contrast(ends[np.flatnonzero(keep) % 2 == k]), 5)
    return dict(event=p.event, source=p.source, shift_mhz=round(p.shift, 5),
                good_channels=keep.sum(), **values)


def main(root, out):
    # Verify the channel ordering convention against a direct quadratic sum.
    toy = np.array([[1., 0.], [2., 3.], [-1., 5.], [4., 2.]])
    direct = sum(a*d-b*c for i, (a,b) in enumerate(toy) for c,d in toy[i+1:])
    assert contrast(toy) == direct and contrast(toy[:, ::-1]) == -direct
    assert contrast(np.array([[1., 0.], [0., 1.]])) > 0
    pairs = spectral_sample(load(root / "cat.csv"))
    assert len(pairs) == 112
    table = [measure(root / (p.event + ".h5"), p) for p in pairs]
    out.mkdir(parents=True, exist_ok=True)
    write_csv(out / "spectra.csv", table)
    print("source, fitted sign, n, positive full, short, long, both parities positive")
    for target in (True, False):
        for up in (True, False):
            b = [r for r in table if (r["source"] == FAV) == target and (r["shift_mhz"] > 0) == up]
            print(FAV if target else "others", "up" if up else "down", len(b),
                  *(sum(r[k] > 0 for r in b) for k in ("full", "short", "long")),
                  sum(min(r["parity0"], r["parity1"]) > 0 for r in b))
    fast = set(p.event for p in sorted((p for p in pairs if p.source == FAV),
                                       key=speed, reverse=True)[:25])
    for label, choose in [
            ("Fastest 25", lambda p: p.event in fast),
            ("Narrow rises", lambda p: p.curvature >= 100 and p.shift > 0),
            ("All rises >=20 MHz", lambda p: p.source == FAV and p.shift >= 20)]:
        sample = [r for p,r in zip(pairs,table) if choose(p)]
        print(label, "n, positive full/short/long", len(sample),
              *(sum(r[k]>0 for r in sample) for k in ("full", "short", "long")))
    discordant = [r["event"] for r in table if r["full"]*r["shift_mhz"] <= 0]
    print("Disagreements:", ", ".join(discordant))
    print("Fast disagreements:", sorted(fast.intersection(discordant)))
    print("Concordant:", len(table)-len(discordant), "of", len(table))


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]))
