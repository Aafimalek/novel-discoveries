#!/usr/bin/env python3
"""Physical eclipse model for HD 42730 under the 'twin' hypothesis, and what it implies for the orbit.

Model: two identical spherical stars (radius R, quadratic limb darkening u1, u2). Near conjunction the
sky-projected separation is s(t) = sqrt(((t - tc)/tau)^2 + b^2) in units of R, where tau = R / v_c is the
time to cross one stellar radius at the relative sky velocity v_c, and b is the minimum separation in
units of R. The observed flux is (2 F - blocked(s)) / 2F.  Fitted: one tc per eclipse, tau, b.

Then, with the stellar radius from the luminosity (TIC: L = 13.53 +/- 0.49 Lsun for the pair, so
L = 6.76 Lsun each for twins) and plausible masses, it tests
  (A) P_orb = 82.169 d, circular orbit (required if the odd and even eclipses are the two eclipses of an
      82-day orbit: equal timing to <0.5 min and equal durations force e ~ 0);
  (B) P_orb = 41.084 d, eccentric orbit with only one eclipse per orbit;
and prints the constraints.  Usage: python3 twin_model.py  (needs data/ from fetch_data.sh)
"""
import glob, os, json
import numpy as np
from astropy.io import fits
from scipy.optimize import least_squares

HERE = os.path.dirname(os.path.abspath(__file__))
G, MSUN, RSUN, DAY = 6.674e-11, 1.989e30, 6.957e8, 86400.0
U1, U2 = 0.36, 0.22          # quadratic limb darkening, TESS band, Teff ~5700 K, logg ~3.7 (approximate)

# ---------------------------------------------------------------- occultation of one disc by an equal disc
NR = 400
rr = (np.arange(NR) + 0.5) / NR
mu = np.sqrt(1 - rr ** 2)


def blocked_frac(s, u1=U1, u2=U2):
    """fraction of ONE star's flux hidden by an equal star at centre separation s (units of R)"""
    I = 1 - u1 * (1 - mu) - u2 * (1 - mu) ** 2
    F = np.sum(I * 2 * np.pi * rr) / NR
    s = np.atleast_1d(s)
    out = np.zeros_like(s, dtype=float)
    for j, sj in enumerate(s):
        if sj >= 2:
            continue
        if sj <= 1e-9:
            out[j] = 1.0
            continue
        c = (rr ** 2 + sj ** 2 - 1) / (2 * rr * sj)
        alpha = np.arccos(np.clip(c, -1, 1))          # half-angle of the covered arc at radius rr
        out[j] = np.sum(I * 2 * rr * alpha) / NR / F
    return out


# ---------------------------------------------------------------- data (same eclipses as analyze.py)
summ = json.load(open(os.path.join(HERE, "results", "summary.json")))
T0, P = summ["T0"], summ["P"]
segs = []
for fn in sorted(glob.glob(os.path.join(HERE, "data", "*s_lc.fits"))):
    h = fits.open(fn); d = h[1].data
    q = (d["QUALITY"] == 0) & np.isfinite(d["PDCSAP_FLUX"])
    t = np.array(d["TIME"][q], float); f = np.array(d["PDCSAP_FLUX"][q], float); e = np.array(d["PDCSAP_FLUX_ERR"][q], float)
    med = np.median(f); f /= med; e /= med
    n = np.round((t.mean() - T0) / P)
    for k in (n - 1, n, n + 1):
        tc = T0 + k * P
        m = np.abs(t - tc) < 1.0
        if m.sum() < 400 or not (np.abs(t - tc) < 0.05).any():
            continue
        segs.append(dict(t=t[m], f=f[m], e=e[m], tc=tc))
ne = len(segs)


def model(tt, tc, tau, b, c0, c1):
    s = np.sqrt(((tt - tc) / tau) ** 2 + b ** 2)
    return (1 - blocked_frac(s) / 2) * (c0 + c1 * (tt - tc))


def resid(p):
    tau, b = p[0], p[1]
    out = []
    for i, sg in enumerate(segs):
        tc, c0, c1 = p[2 + 3 * i: 5 + 3 * i]
        out.append((sg["f"] - model(sg["t"], tc, tau, b, c0, c1)) / sg["e"])
    return np.concatenate(out)


p0 = [0.12, 1.75] + sum(([sg["tc"], 1.0, 0.0] for sg in segs), [])
fit = least_squares(resid, p0, x_scale="jac")
J = fit.jac; dof = len(fit.fun) - len(fit.x); chi2r = np.sum(fit.fun ** 2) / dof
cov = np.linalg.inv(J.T @ J) * chi2r
tau, b = fit.x[0], fit.x[1]
etau, eb = np.sqrt(cov[0, 0]), np.sqrt(cov[1, 1])
depth = blocked_frac(np.array([b]))[0] / 2
print(f"twin-model fit to {ne} eclipses: tau = R/v_c = {tau*24:.4f} +/- {etau*24:.4f} h, "
      f"b = {b:.4f} +/- {eb:.4f} R, model depth = {depth*100:.3f} %, reduced chi2 = {chi2r:.2f}")
# systematic: limb darkening +-0.1 on u1
for du in (-0.1, 0.1):
    U1s = U1
    def r2(p):
        tau_, b_ = p[0], p[1]
        o = []
        for i, sg in enumerate(segs):
            tc, c0, c1 = p[2 + 3 * i: 5 + 3 * i]
            s = np.sqrt(((sg["t"] - tc) / tau_) ** 2 + b_ ** 2)
            o.append((sg["f"] - (1 - blocked_frac(s, U1s + du, U2) / 2) * (c0 + c1 * (sg["t"] - tc))) / sg["e"])
        return np.concatenate(o)
    f2 = least_squares(r2, fit.x, x_scale="jac")
    print(f"   with u1 = {U1 + du:.2f}: tau = {f2.x[0]*24:.4f} h, b = {f2.x[1]:.4f}")

# ---------------------------------------------------------------- orbit tests
L_pair, eL = 13.53, 0.49              # TIC v8.2 luminosity of the unresolved pair (Lsun)
res = []
for Teff in (5600.0, 5850.0):
    R_lum = np.sqrt(L_pair / 2) / (Teff / 5772.0) ** 2    # each twin
    for M_each in (1.1, 1.6):
        Mt = 2 * M_each * MSUN
        for Porb in (82.168842, 41.084421):
            a = (G * Mt * (Porb * DAY) ** 2 / (4 * np.pi ** 2)) ** (1 / 3)
            v_circ = 2 * np.pi * a / (Porb * DAY)                 # m/s
            R_pred_circ = v_circ * tau * DAY / RSUN                 # radius implied if the orbit is circular
            res.append((Teff, R_lum, M_each, Porb, a / RSUN, R_pred_circ))
print("\nradius implied by the eclipse duration for a CIRCULAR orbit, vs. radius from the luminosity:")
print(" Teff   R_lum   M_each  P_orb    a/Rsun   R_implied(circular)")
for r in res:
    print(f" {r[0]:.0f}  {r[1]:.2f}   {r[2]:.1f}    {r[3]:.3f}  {r[4]:.1f}   {r[5]:.2f}")

# (B) eccentric 41-day orbit: one eclipse only.
# At the eclipsing conjunction (true anomaly nu = 90 deg - omega) the relative sky velocity is
# v_c = v_circ (1 + e sin w)/sqrt(1-e^2); the separations at the two conjunctions are
# r = a (1-e^2)/(1 +- e sin w).  No second eclipse requires r_other cos i > 2R, i.e.
# (1 + e sin w)/(1 - e sin w) > 2/b.
q_min = 2 / b
esw_min = (q_min - 1) / (q_min + 1)
print(f"\n(B) P = 41.084 d with a single eclipse per orbit requires e*sin(omega) > {esw_min:.3f} "
      f"(separation ratio of the two conjunctions > 2/b = {q_min:.3f}).")
for Teff in (5600.0, 5850.0):
    R_lum = np.sqrt(L_pair / 2) / (Teff / 5772.0) ** 2
    for M_each in (1.1, 1.6):
        Mt = 2 * M_each * MSUN
        a = (G * Mt * (41.084421 * DAY) ** 2 / (4 * np.pi ** 2)) ** (1 / 3)
        v_circ = 2 * np.pi * a / (41.084421 * DAY)
        need = R_lum * RSUN / (tau * DAY) / v_circ       # = (1 + e sin w)/sqrt(1-e^2)
        print(f"   Teff {Teff:.0f}, M_each {M_each}: v_c / v_circ = (1 + e sin w)/sqrt(1-e^2) = {need:.3f}")

# allowed eccentricity range for (B): x = e sin w in [esw_min, e], (1 + x)/sqrt(1 - e^2) = k
ks = []
for Teff in (5600.0, 5850.0):
    R_lum = np.sqrt(L_pair / 2) / (Teff / 5772.0) ** 2
    for M_each in (1.1, 1.6):
        Mt = 2 * M_each * MSUN
        a = (G * Mt * (41.084421 * DAY) ** 2 / (4 * np.pi ** 2)) ** (1 / 3)
        ks.append(R_lum * RSUN / (tau * DAY) / (2 * np.pi * a / (41.084421 * DAY)))
emins, emaxs = [], []
for k in ks:
    e_lo = max((k ** 2 - 1) / (k ** 2 + 1), esw_min)          # x = e (omega = 90 deg)
    e_hi = np.sqrt(1 - ((1 + esw_min) / k) ** 2)               # x = esw_min
    emins.append(e_lo); emaxs.append(e_hi)
print(f"   => eccentricity between {min(emins):.2f} and {max(emaxs):.2f} over Teff 5600-5850 K and 1.1-1.6 Msun per star "
      f"(e*sin(omega) >= {esw_min:.3f}); the Gaia DR3 value e = 0.873 would need (1+e sin w)/sqrt(1-e^2) >= "
      f"{(1 + esw_min) / np.sqrt(1 - 0.873**2):.2f}, outside the allowed {min(ks):.2f}-{max(ks):.2f}.")

# figure: twin model vs data
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
fig, ax = plt.subplots(2, 1, figsize=(7, 5), sharex=True, gridspec_kw=dict(height_ratios=[3, 1]))
for i, sg in enumerate(segs):
    tc, c0, c1 = fit.x[2 + 3 * i: 5 + 3 * i]
    base = c0 + c1 * (sg["t"] - tc)
    x = (sg["t"] - tc) * 24
    ax[0].plot(x, sg["f"] / base, ".", ms=1, color="k", alpha=0.3)
    ax[1].plot(x, (sg["f"] - model(sg["t"], tc, tau, b, c0, c1)) / base * 1e3, ".", ms=1, color="k", alpha=0.3)
xx = np.linspace(-0.4, 0.4, 600)
ax[0].plot(xx * 24, 1 - blocked_frac(np.sqrt((xx / tau) ** 2 + b ** 2)) / 2, "r-", lw=1.2, label="two identical limb-darkened stars")
ax[0].legend(fontsize=8); ax[0].set_ylabel("relative flux")
ax[1].set_ylabel("resid. (ppt)"); ax[1].set_xlabel("hours from mid-eclipse"); ax[1].set_ylim(-3, 3)
ax[0].set_xlim(-8, 8)
plt.tight_layout(); plt.savefig(os.path.join(HERE, "figures", "twin_model.png"), dpi=110)
