"""Diurnal noise check: hourly RMS of the processed 2-8 Hz data at each station, by local hour.

Reads the processed day cache written by matched_filter.py (cache/proc) and writes
data/hourly_noise.json. Local time is Pacific Standard Time (UTC-8) for every scan day.
"""
import json
import numpy as np
import matched_filter as M

C = M.C
SR = int(M.SR)


def main():
    out = {}
    for sta in C.STATIONS:
        per_hour = {h: [] for h in range(24)}
        for day in C.SCAN_DAYS:
            try:
                d, v = M.load_day(sta, day)["BHZ"]
            except (FileNotFoundError, KeyError):
                continue
            for h in range(24):
                a, b = h * 3600 * SR, (h + 1) * 3600 * SR
                seg, ok = d[a:b], v[a:b]
                if ok.mean() > 0.5:
                    per_hour[(h - 8) % 24].append(float(np.sqrt(np.mean(seg[ok].astype(np.float64) ** 2))))
        out[sta] = {str(h): (float(np.median(x)) if x else None) for h, x in per_hour.items()}
    summary = {}
    for sta, hours in out.items():
        vals = [v for v in hours.values() if v is not None]
        summary[sta] = {"quietest_local_hour": min(hours, key=lambda h: hours[h] or np.inf),
                        "noisiest_local_hour": max(hours, key=lambda h: hours[h] or -np.inf),
                        "noisiest_over_quietest": max(vals) / min(vals)}
    json.dump({"units": "counts, BHZ after 2-8 Hz filter", "local_time": "UTC-8",
               "median_hourly_rms": out, "summary": summary},
              open("data/hourly_noise.json", "w", newline="\n"), indent=1)
    for sta, s in summary.items():
        print(sta, s)


if __name__ == "__main__":
    main()
