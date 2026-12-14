"""Data coverage and catalogue cross-checks for the null claims (added after the plan; see README).

1. Uptime: for every template and window, the fraction of time with at least 8 valid channels
   (the detector's own requirement), from the processed day cache (cache/proc).
2. Catalogue cross-check: for each primary detection in B, F or C without a catalogued event in the
   source volume within 2 s, ComCat events within 300 km
   and +-2 min, SCEDC events within 300 km and +-2 min, and ComCat M >= 5.5 events worldwide
   in the preceding 20 min (needs network access).
Writes data/coverage.json.
"""
import csv, json, sys, urllib.request
from datetime import datetime, timedelta, timezone
import numpy as np
import matched_filter as M
from analyze import ts, window_of, dist_km, WIN

C = M.C
SR = int(M.SR)


def uptime():
    meta, _ = M.load_templates()
    frac = {w: [] for w in WIN}
    for w, (a, b) in WIN.items():
        days = sorted({datetime.fromtimestamp(t, timezone.utc).strftime("%Y-%m-%d")
                       for t in np.arange(a, b, 3600.0)})
        valid = {}
        for day in days:
            for sta in C.STATIONS:
                for cha, (d, v) in M.load_day(sta, day).items():
                    valid[(sta, cha, day)] = v
        for m in meta:
            ok_total, n_total = 0, 0
            for day in days:
                t0 = ts(day + "T00:00:00")
                lo = max(0, int(round((a - t0) * SR)))
                hi = min(M.DAY_N, int(round((b - t0) * SR)))
                if hi <= lo:
                    continue
                cnt = np.zeros(hi - lo, np.int16)
                for ch in m["channels"]:
                    v = valid.get((ch["station"], ch["channel"], day))
                    if v is None:
                        continue
                    mo = ch["moveout_samples"]
                    cnt += v[lo + mo:hi + mo]
                ok_total += int((cnt >= C.MIN_CHANNELS_AT_DETECTION).sum())
                n_total += hi - lo
            frac[w].append(ok_total / n_total)
    return {w: {"median": float(np.median(f)), "min": float(np.min(f)), "max": float(np.max(f))}
            for w, f in frac.items()}


def query(url):
    with urllib.request.urlopen(url, timeout=120) as r:
        return r.read().decode()


def catalogue_check():
    rows = [r for r in csv.DictReader(open("data/detections.csv"))
            if r["direction"] == "forward" and r["k"] == "9.0" and r["subset"] == "all"]
    cat = [ts(r["time"]) for r in csv.DictReader(open("data/comcat.csv")) if r["net"] == "ci"
           and dist_km(float(r["latitude"]), float(r["longitude"])) <= C.TEMPLATE_RADIUS_KM
           and C.TEMPLATE_DEPTH_KM[0] <= float(r["depth"]) <= C.TEMPLATE_DEPTH_KM[1]]
    uncat = [r["origin_time"] for r in rows if window_of(ts(r["origin_time"]))
             and not any(abs(ts(r["origin_time"]) - t) <= C.ASSOCIATION_S for t in cat)]
    out = []
    for t in uncat:
        t0 = datetime.fromtimestamp(ts(t), timezone.utc)
        f = lambda dt: (t0 + dt).strftime("%Y-%m-%dT%H:%M:%S")
        local = query("https://earthquake.usgs.gov/fdsnws/event/1/query?format=csv"
                      f"&starttime={f(timedelta(minutes=-2))}&endtime={f(timedelta(minutes=2))}"
                      f"&latitude={C.MAINSHOCK_LAT}&longitude={C.MAINSHOCK_LON}&maxradiuskm=300")
        scedc = query("https://service.scedc.caltech.edu/fdsnws/event/1/query?format=text"
                      f"&starttime={f(timedelta(minutes=-2))}&endtime={f(timedelta(minutes=2))}"
                      f"&latitude={C.MAINSHOCK_LAT}&longitude={C.MAINSHOCK_LON}&maxradius=2.7")
        glob = query("https://earthquake.usgs.gov/fdsnws/event/1/query?format=csv&minmagnitude=5.5"
                     f"&starttime={f(timedelta(minutes=-20))}&endtime={f(timedelta(0))}")
        events = lambda text: [l for l in text.splitlines()[1:] if l.strip() and not l.startswith("#")]
        loc = events(local)
        sc = [l for l in events(scedc) if "|" in l]
        out.append({"detection": t, "comcat_300km_2min": loc, "scedc_300km_2min": sc,
                    "comcat_global_m55_prev20min": events(glob)})
    return out


def main():
    cov = {"uptime_fraction_with_8_valid_channels": uptime()}
    if "--offline" not in sys.argv:
        cov["catalogue_check"] = catalogue_check()
        cov["catalogue_check_retrieved_utc"] = datetime.now(timezone.utc).isoformat(timespec="seconds")
    json.dump(cov, open("data/coverage.json", "w", newline="\n"), indent=1)
    print(json.dumps(cov["uptime_fraction_with_8_valid_channels"]))
    for c in cov.get("catalogue_check", []):
        print(c["detection"], len(c["comcat_300km_2min"]), len(c["scedc_300km_2min"]),
              len(c["comcat_global_m55_prev20min"]))


if __name__ == "__main__":
    main()
