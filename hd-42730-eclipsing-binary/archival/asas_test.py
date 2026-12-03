"""ASAS-3 (2000-2009) test of the TESS eclipse ephemeris of HD 42730.
1. Mean magnitude offset of points inside predicted eclipses vs. 20000 random ephemeris phase shifts.
2. Timing: chi^2 of the TESS eclipse template (in magnitudes) vs. a shift of the predicted times.
usage: python3 asas_test.py asas3.txt [aperture=4]
"""
import sys
import numpy as np

fn = sys.argv[1]
ap = int(sys.argv[2]) if len(sys.argv) > 2 else 4
T0, P = 1480.51010, 41.084421          # TESS ephemeris (BTJD)
DEP, T14, T12 = 0.04186, 0.41524, 0.16192   # TESS trapezoid (flux)

rows = [l.split() for l in open(fn) if l.strip() and not l.startswith("#")]
rows = [r for r in rows if len(r) >= 12]
d = np.array([[float(x) for x in r[:11]] for r in rows])
grade = np.array([r[11] for r in rows])
t = d[:, 0] + 2450000 - 2457000         # HJD - 2457000 (HJD vs BJD_TDB differs by < 0.001 d)
mag = d[:, 1 + ap]
good = np.isin(grade, ["A", "B"]) & (mag < 20)
t, mag = t[good], mag[good]
dm = mag - np.median(mag)
sd = 1.4826 * np.median(np.abs(dm))


def depth_mag(dt):
    x = np.abs(dt)
    y = np.zeros_like(dt)
    full = x <= T14 / 2 - T12
    ing = (x > T14 / 2 - T12) & (x < T14 / 2)
    y[full] = DEP
    y[ing] = DEP * (T14 / 2 - x[ing]) / T12
    return -2.5 * np.log10(1 - y)


def stat(shift_frac):
    dt = (((t - T0) / P - shift_frac + 0.5) % 1 - 0.5) * P
    w = depth_mag(dt)
    k = w > 0
    if k.sum() == 0:
        return np.nan, 0
    # matched-filter amplitude: least-squares scale of the template
    return np.sum(dm[k] * w[k]) / np.sum(w[k] ** 2), k.sum()


amp, n_in = stat(0.0)
rng = np.random.default_rng(1)
shifts = rng.uniform(0.02, 0.98, 20000)
null = np.array([stat(s)[0] for s in shifts])
null = null[np.isfinite(null)]
p = np.mean(null >= amp)
cycles = np.round((t - T0) / P)
dt0 = (((t - T0) / P + 0.5) % 1 - 0.5) * P
inecl = depth_mag(dt0) > 0
print(f"ASAS-3 aperture {ap}: {len(t)} A/B-grade points, HJD span {t.min()+2457000:.1f}-{t.max()+2457000:.1f}, robust scatter {sd:.4f} mag")
print(f"points inside predicted eclipses: {n_in}, from cycles {sorted(set(int(c) for c in cycles[inecl]))}")
print(f"matched-filter eclipse amplitude at the TESS ephemeris: {amp:.2f} x TESS depth "
      f"(+/- {sd / np.sqrt(np.sum(depth_mag(dt0[inecl])**2)):.2f} from scatter)")
print(f"random-phase null: mean {null.mean():+.3f}, sd {null.std():.3f}; fraction of {len(null)} random shifts with amplitude >= observed: p = {p:.5f}")

# timing scan
best = None
for sh in np.arange(-0.6, 0.6001, 0.005):
    dt = dt0 - sh
    chi2 = np.sum(((dm - depth_mag(dt)) / sd) ** 2)
    if best is None or chi2 < best[0]:
        best = (chi2, sh)
grid = np.arange(-0.6, 0.6001, 0.005)
chis = np.array([np.sum(((dm - depth_mag(dt0 - sh)) / sd) ** 2) for sh in grid])
ok = grid[chis <= chis.min() + 1.0]
print(f"timing: best shift of the predicted eclipses = {best[1]*24:+.1f} h (Delta chi2 = 1 range {ok.min()*24:+.1f} to {ok.max()*24:+.1f} h); "
      f"chi2(no eclipse) - chi2(TESS ephemeris) = {np.sum((dm/sd)**2) - np.sum(((dm - depth_mag(dt0))/sd)**2):.1f}")
