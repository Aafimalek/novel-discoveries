#!/usr/bin/env python3
"""Reproduce the eclipse analysis of HD 42730 (TIC 37500943) from TESS SPOC 2-minute light curves.

Inputs : the six SPOC light-curve FITS files listed in data/files.txt (downloaded from MAST by
         fetch_data.sh; SHA-256 checked there).
Outputs: results/eclipse_times.csv, results/ephemeris.txt, results/alias_test.txt,
         results/secondary_search.txt, results/centroid_test.txt, figures/*.png
Usage  : python3 analyze.py
"""
import os, glob, json
import numpy as np
from astropy.io import fits
from scipy.optimize import least_squares
from scipy.ndimage import uniform_filter1d
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
os.makedirs(os.path.join(HERE, "results"), exist_ok=True)
os.makedirs(os.path.join(HERE, "figures"), exist_ok=True)
files = sorted(glob.glob(os.path.join(HERE, "data", "*s_lc.fits")))
assert len(files) == 6, files


def load(fn):
    h = fits.open(fn)
    d = h[1].data
    q = (d["QUALITY"] == 0) & np.isfinite(d["PDCSAP_FLUX"]) & np.isfinite(d["TIME"])
    t = np.array(d["TIME"][q], float)
    f = np.array(d["PDCSAP_FLUX"][q], float)
    e = np.array(d["PDCSAP_FLUX_ERR"][q], float)
    c1 = np.array(d["MOM_CENTR1"][q], float)
    c2 = np.array(d["MOM_CENTR2"][q], float)
    med = np.median(f)
    return dict(sector=h[0].header["SECTOR"], t=t, f=f / med, e=e / med, c1=c1, c2=c2,
                crowd=h[1].header.get("CROWDSAP"), flfr=h[1].header.get("FLFRCSAP"))


S = [load(fn) for fn in files]

# ---------------------------------------------------------------- 1. find individual eclipses
def local_detrend(t, f, mask_center=None, half=0.4, win=1.5):
    """Divide by a straight line fitted to data within `win` d of the event, excluding +-half d."""
    m = np.abs(t - mask_center) < win
    oot = m & (np.abs(t - mask_center) > half)
    p = np.polyfit(t[oot] - mask_center, f[oot], 1)
    return m, f[m] / np.polyval(p, t[m] - mask_center)


events = []
for s in S:
    t, f = s["t"], s["f"]
    # coarse detection: 1-hour running mean below 1 - 2%
    k = 30
    cs = uniform_filter1d(f, k, mode="nearest")
    low = np.where(cs < 0.98)[0]
    if len(low) == 0:
        continue
    groups = np.split(low, np.where(np.diff(t[low]) > 0.5)[0] + 1)
    for g in groups:
        tc = t[g][np.argmin(cs[g])]
        events.append((s["sector"], tc))
print("eclipses found:", events)


# ---------------------------------------------------------------- 2. common-shape eclipse model
def trapezoid(tt, tmid, depth, T14, T12):
    x = np.abs(tt - tmid)
    y = np.zeros_like(tt)
    full = x <= T14 / 2 - T12
    ing = (x > T14 / 2 - T12) & (x < T14 / 2)
    y[full] = depth
    y[ing] = depth * (T14 / 2 - x[ing]) / T12
    return 1 - y


def smooth_model(tt, tmid, depth, T14, T12):
    # trapezoid with rounded bottom (limb darkening proxy): depth * (1 - c*(x/(T14/2))^2) in the flat part
    return trapezoid(tt, tmid, depth, T14, T12)


segs = []
for sec, tc in events:
    s = [z for z in S if z["sector"] == sec][0]
    m, fr = local_detrend(s["t"], s["f"], tc)
    segs.append(dict(sector=sec, t=s["t"][m], f=fr, e=s["e"][m], tc0=tc))

ne = len(segs)


def resid(p):
    depth, T14, T12 = p[ne:ne + 3]
    out = []
    for i, sg in enumerate(segs):
        out.append((sg["f"] - trapezoid(sg["t"], p[i], depth, T14, T12)) / sg["e"])
    return np.concatenate(out)


p0 = [sg["tc0"] for sg in segs] + [0.043, 0.26, 0.08]
lb = [sg["tc0"] - 0.2 for sg in segs] + [0.0, 0.05, 0.005]
ub = [sg["tc0"] + 0.2 for sg in segs] + [0.2, 0.6, 0.3]
fit = least_squares(resid, p0, bounds=(lb, ub))
J = fit.jac
dof = len(fit.fun) - len(fit.x)
chi2r = np.sum(fit.fun ** 2) / dof
cov = np.linalg.inv(J.T @ J) * chi2r
err = np.sqrt(np.diag(cov))
depth, T14, T12 = fit.x[ne:ne + 3]
with open(os.path.join(HERE, "results", "eclipse_times.csv"), "w") as fo:
    fo.write("sector,t_mid_BTJD,sigma_d\n")
    for i, sg in enumerate(segs):
        fo.write(f"{sg['sector']},{fit.x[i]:.6f},{err[i]:.6f}\n")
shape = dict(depth=depth, depth_err=err[ne], T14_days=T14, T14_err=err[ne + 1], T12_days=T12,
             T12_err=err[ne + 2], reduced_chi2=chi2r)
print("shape", shape)

# ---------------------------------------------------------------- 3. linear ephemeris
tm = fit.x[:ne]
sm = err[:ne]
# integer cycle numbers from a trial period (consecutive-event spacing)
Ptrial = (tm[-1] - tm[-2])
n = np.round((tm - tm[0]) / Ptrial).astype(int)
A = np.vstack([np.ones(ne), n]).T
W = np.diag(1 / sm ** 2)
covP = np.linalg.inv(A.T @ W @ A)
T0, P = covP @ A.T @ W @ tm
res = tm - (T0 + P * n)
chi2 = np.sum((res / sm) ** 2)
scale = max(1.0, np.sqrt(chi2 / (ne - 2)))
eT0, eP = np.sqrt(np.diag(covP)) * scale
lines = [f"cycles n = {[int(x) for x in n]}",
         f"T0 = {T0:.5f} +/- {eT0:.5f} BTJD (BJD_TDB - 2457000)",
         f"P  = {P:.6f} +/- {eP:.6f} d",
         f"O-C (minutes) = {[round(float(x) * 1440, 2) for x in res]}",
         f"chi2 = {chi2:.2f} for {ne - 2} dof (errors scaled by {scale:.2f})",
         f"common shape: depth = {depth*100:.3f} +/- {err[ne]*100:.3f} %, T14 = {T14*24:.2f} +/- {err[ne+1]*24:.2f} h, "
         f"ingress = {T12*24:.2f} +/- {err[ne+2]*24:.2f} h, reduced chi2 = {chi2r:.2f}"]
open(os.path.join(HERE, "results", "ephemeris.txt"), "w").write("\n".join(lines) + "\n")
print("\n".join(lines))

# ---------------------------------------------------------------- 4. shorter-period aliases
# For P/k (k = 2..20), list predicted eclipse times that fall inside good data and check the data there.
alias_lines = []
allt = np.concatenate([s["t"] for s in S]); allf = np.concatenate([s["f"] for s in S])
order = np.argsort(allt); allt, allf = allt[order], allf[order]
for k in range(2, 21):
    Pk = P / k
    nmin = int(np.floor((allt.min() - T0) / Pk)) - 1
    nmax = int(np.ceil((allt.max() - T0) / Pk)) + 1
    covered_flat = 0
    for j in range(nmin, nmax + 1):
        tp = T0 + j * Pk
        if j % k == 0:
            continue  # these coincide with true eclipses
        m = np.abs(allt - tp) < T14 / 2
        if m.sum() > 0.8 * (T14 * 1440 / 2):   # >= 80% of 2-min cadences in the eclipse window present
            if np.median(allf[m]) > 1 - depth / 4:
                covered_flat += 1
    alias_lines.append(f"P/{k} = {Pk:.4f} d: {covered_flat} predicted eclipses fall in well-covered data and are absent")
open(os.path.join(HERE, "results", "alias_test.txt"), "w").write("\n".join(alias_lines) + "\n")
print("\n".join(alias_lines[:5]), "...")

# ---------------------------------------------------------------- 5. phase coverage and secondary-eclipse search
ph = ((allt - T0) / P) % 1.0
# bin each sector to 10 min, mask primary eclipses, divide by a 1.5-d running median
bt, bf = [], []
for s_ in S:
    t, f = s_["t"], s_["f"]
    k = np.floor((t - t[0]) / (10 / 1440)).astype(int)
    cnt = np.bincount(k); ok = cnt >= 3
    tb = (np.bincount(k, t)[ok] / cnt[ok]); fb = (np.bincount(k, f)[ok] / cnt[ok])
    inecl = np.abs(((tb - T0 + 0.5 * P) % P) - 0.5 * P) < T14
    fm = np.where(inecl, np.nan, fb)
    tr = np.array([np.nanmedian(fm[np.abs(tb - x) < 0.75]) for x in tb])
    bt.append(tb); bf.append(fb / tr)
allt = np.concatenate(bt); det = np.concatenate(bf)
ph = ((allt - T0) / P) % 1.0
nb = 400
edges = np.linspace(0, 1, nb + 1)
cov_frac = np.zeros(nb); binmed = np.full(nb, np.nan)
for i in range(nb):
    m = (ph >= edges[i]) & (ph < edges[i + 1]) & np.isfinite(det)
    cov_frac[i] = m.sum()
    if m.sum() > 10:
        binmed[i] = np.median(det[m])
covered = np.mean(cov_frac > 10)
# box search for a secondary eclipse with the primary's duration, away from phase 0
dur_ph = T14 / P
best = (0, None)
sig = 1.4826 * np.nanmedian(np.abs(det[np.isfinite(det)] - 1))
for c in np.arange(0.05, 0.95, 0.001):
    m = (np.abs(ph - c) < dur_ph / 2) & np.isfinite(det)
    if m.sum() < 10:
        continue
    dd = 1 - np.mean(det[m])
    snr = dd / (sig / np.sqrt(m.sum()))
    if snr > best[0]:
        best = (snr, c, dd, int(m.sum()))
sec_lines = [f"phase coverage (fraction of 400 phase bins with >10 points): {covered:.3f}",
             f"point-to-point scatter (robust, 10-min bins): {sig*1e6:.0f} ppm",
             f"strongest box dip of primary duration at phases 0.05-0.95: SNR = {best[0]:.1f} at phase {best[1]:.3f}, "
             f"depth = {best[2]*1e6:.0f} ppm, n = {best[3]}"]
open(os.path.join(HERE, "results", "secondary_search.txt"), "w").write("\n".join(sec_lines) + "\n")
print("\n".join(sec_lines))


# per-epoch test at phase 0.5 and at the phase of the strongest box dip (red-noise check)
epoch_lines = []
for s_ in S:
    t, f = s_["t"], s_["f"]
    for phc in (0.5, round(best[1], 3)):
        n0 = np.ceil((t.min() - T0) / P - phc); n1 = np.floor((t.max() - T0) / P - phc)
        for nn in np.arange(n0, n1 + 1):
            tc = T0 + (nn + phc) * P
            inn = np.abs(t - tc) < T14 / 2
            oot = (np.abs(t - tc) > T14 / 2 + 0.1) & (np.abs(t - tc) < T14 / 2 + 0.8)
            if inn.sum() > 100 and oot.sum() > 100:
                pp = np.polyfit(t[oot] - tc, f[oot], 2)
                dep = 1 - np.mean(f[inn] / np.polyval(pp, t[inn] - tc))
                epoch_lines.append(f"S{s_['sector']} phase {phc}: t = {tc:.3f}, mean depth in a {T14*24:.1f}-h window = {dep*1e6:+.0f} ppm")
with open(os.path.join(HERE, "results", "secondary_search.txt"), "a") as fo:
    fo.write("per-epoch checks (quadratic local baseline):\n" + "\n".join(epoch_lines) + "\n")
print("\n".join(epoch_lines))

# ---------------------------------------------------------------- 6. centroid test
cen_lines = []
for i, sg in enumerate(segs):
    s = [z for z in S if z["sector"] == sg["sector"]][0]
    t = s["t"]
    tmid = fit.x[i]
    inn = np.abs(t - tmid) < (T14 / 2 - T12)
    oot = (np.abs(t - tmid) > T14) & (np.abs(t - tmid) < T14 + 0.5)
    d1 = np.nanmedian(s["c1"][inn]) - np.nanmedian(s["c1"][oot])
    d2 = np.nanmedian(s["c2"][inn]) - np.nanmedian(s["c2"][oot])
    n1 = 1.4826 * np.nanmedian(np.abs(s["c1"][oot] - np.nanmedian(s["c1"][oot]))) / np.sqrt(inn.sum())
    n2 = 1.4826 * np.nanmedian(np.abs(s["c2"][oot] - np.nanmedian(s["c2"][oot]))) / np.sqrt(inn.sum())
    cen_lines.append(f"S{sg['sector']}: in-eclipse minus out-of-eclipse flux-weighted centroid: "
                     f"dcol = {d1*1e3:+.2f} +/- {n1*1e3:.2f} mpix, drow = {d2*1e3:+.2f} +/- {n2*1e3:.2f} mpix "
                     f"(CROWDSAP = {s['crowd']:.4f})")
open(os.path.join(HERE, "results", "centroid_test.txt"), "w").write("\n".join(cen_lines) + "\n")
print("\n".join(cen_lines))

# ---------------------------------------------------------------- 7. figures
fig, ax = plt.subplots(len(S), 1, figsize=(10, 1.6 * len(S)))
for a, s in zip(ax, S):
    a.plot(s["t"], s["f"], ",k")
    a.set_ylabel(f"S{s['sector']}", fontsize=8)
    a.set_ylim(0.95, 1.01)
    for j in range(-200, 200):
        tp = T0 + j * P
        if s["t"].min() - 1 < tp < s["t"].max() + 1:
            a.axvline(tp, color="r", alpha=0.3)
ax[-1].set_xlabel("BTJD (BJD_TDB - 2457000)")
fig.suptitle("HD 42730 (TIC 37500943): TESS SPOC 2-min PDCSAP flux; red = predicted primary eclipses")
plt.tight_layout(); plt.savefig(os.path.join(HERE, "figures", "sectors.png"), dpi=90)

fig, ax = plt.subplots(1, 2, figsize=(11, 3.6))
for i, sg in enumerate(segs):
    ax[0].plot((sg["t"] - fit.x[i]) * 24, sg["f"] - 0.012 * i, ".", ms=1.5, label=f"S{sg['sector']}")
    tt = np.linspace(-0.4, 0.4, 500) + fit.x[i]
    ax[0].plot((tt - fit.x[i]) * 24, trapezoid(tt, fit.x[i], depth, T14, T12) - 0.012 * i, "r-", lw=0.8)
ax[0].set_xlim(-8, 8); ax[0].set_xlabel("hours from mid-eclipse"); ax[0].set_ylabel("relative flux (offset)")
ax[0].legend(fontsize=7, loc="lower left")
ax[1].plot(ph, det, ".k", ms=0.5, alpha=0.4)
bc = 0.5 * (edges[1:] + edges[:-1])
ax[1].plot(bc, binmed, "r.", ms=3)
ax[1].set_ylim(0.95, 1.01); ax[1].set_xlabel(f"phase (P = {P:.4f} d)"); ax[1].set_ylabel("detrended flux")
plt.tight_layout(); plt.savefig(os.path.join(HERE, "figures", "eclipses_and_phase.png"), dpi=110)

json.dump(dict(T0=T0, T0_err=eT0, P=P, P_err=eP, **{k: float(v) for k, v in shape.items()},
               n_eclipses=ne, sectors=[int(s["sector"]) for s in S]),
          open(os.path.join(HERE, "results", "summary.json"), "w"), indent=1)
