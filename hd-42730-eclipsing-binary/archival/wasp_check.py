"""SuperWASP (2006-2008) check of HD 42730 at the TESS-predicted eclipse times.
usage: python3 wasp_check.py wasp1.csv"""
import sys, csv
import numpy as np
T0, P, T14 = 1480.51010, 41.084421, 0.41524
r = list(csv.reader(open(sys.argv[1])))[1:]
a = np.array([[float(x[0]), float(x[2])] for x in r])
t, m = a[:, 0] - 2457000, a[:, 1]
dt = (((t - T0) / P + 0.5) % 1 - 0.5) * P
cyc = np.round((t - T0) / P)
print(f"{len(t)} points, HJD {t.min()+2457000:.1f}-{t.max()+2457000:.1f}, robust scatter {1.4826*np.median(np.abs(m-np.median(m))):.4f} mag")
for c in np.unique(cyc[np.abs(dt) < T14 / 2]):
    inn = (cyc == c) & (np.abs(dt) < T14 / 2)
    night = np.floor(t[inn][0])
    same = (np.floor(t) == night) & (np.abs(dt) >= T14 / 2)
    near = (np.abs(t - (T0 + c * P)) < 3) & (np.abs(dt) >= T14 / 2)
    print(f"cycle {int(c)}: {inn.sum()} points in predicted eclipse (dt {dt[inn].min()*24:+.1f} to {dt[inn].max()*24:+.1f} h); "
          f"same-night out-of-eclipse points: {same.sum()}; in-eclipse minus +-3-day out-of-eclipse median: "
          f"{np.median(m[inn]) - np.median(m[near]):+.3f} mag (expected about +0.045)")
