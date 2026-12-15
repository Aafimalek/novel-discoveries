"""Refit the fast phase by fold. Test slow, stationary and contaminating spectra."""

import numpy as np
from scipy.optimize import nnls

from check import astrometry, fit, project, rv, scan, verify
from disentangle import F, fixed, groups, matrix, orbit, prepare, shared
from spectra import regress, shifts


def main():
    verify()
    t, x, _ = orbit("A")
    tb, b, _ = orbit("B")
    A = prepare("A", True)
    B = prepare("B", True)
    g = groups(tb)
    h = groups(t)
    sky = fit(astrometry("A"))
    z, K, _ = project(sky, tb)
    ax = -z / K
    seed = scan(rv("B"))[0]
    y = shifts()[1]
    allk, template, _ = shared(A, x, np.isfinite(t))
    rows = []
    for j in np.unique(g):
        train = g != j
        # Only training calcium shifts enter the fitted fast phase and frequency.
        _, c, P = regress(tb, y, b, train, seed)
        phase = 2 * np.pi * tb / P
        u = (np.cos(phase) * c[1] + np.sin(phase) * c[2]) / np.linalg.norm(c[1:3])
        row = []
        for model in ["p", "pi", "po", "psi", "poi"]:
            k, _, pred = fixed(B, template, matrix(b, u, model), train)
            row.append(np.linalg.norm((B - pred)[~train]) ** 2)
        # A direct contaminant would follow A's orbit at B's observation times.
        # Compare on the SAME inner tracks, refitting just the line strengths.
        tracks = matrix(b, u, "poi") @ k[:4] + k[4]
        components = np.exp(tracks[:, :, None] * F) * template
        spill = (
            (1 - allk[2]) * np.exp(allk[0] * ax[:, None] * F)
            + allk[2] * np.exp(-allk[1] * ax[:, None] * F)
        ) * template
        for extra in [components[1], np.broadcast_to(template, B.shape), spill]:
            D = np.stack([components[0], components[2], extra])
            amp = nnls(
                D[:, train].copy().view(float).reshape(3, -1).T,
                B[train].copy().view(float).ravel(),
            )[0]
            pred = np.einsum("ctf,c->tf", D, amp)
            row.append(np.linalg.norm((B - pred)[~train]) ** 2)
        rows.append(row)
    loss = np.array(rows)
    print(
        "Group prediction sums p pi po psi poi | same inner tracks moving / rest at A / spill from A",
        loss.sum(0).round(6),
    )
    print(
        "Moving wins vs p pi po psi",
        np.sum(loss[:, 4, None] < loss[:, :4], 0),
        "of",
        len(rows),
    )
    print(
        "Moving wins vs rest at A / spill from A",
        np.sum(loss[:, 5, None] < loss[:, 6:], 0),
    )
    assert loss[:, 4].sum() < loss[:, 0].sum()
    # Effect of the A template selection on B, keeping the full B phase.
    _, _, u = orbit("B")
    k = []
    for j in np.unique(h):
        _, T, _ = shared(A, x, h != j)
        k.append(fixed(B, T, matrix(b, u, "poi"), np.isfinite(tb))[0])
    print(
        "B fit omitting reference groups of A, range",
        np.min(k, 0).round(3),
        np.max(k, 0).round(3),
    )
    print(
        "PASS: the three-track model beats a single B spectrum after phase refitting."
    )


if __name__ == "__main__":
    main()
