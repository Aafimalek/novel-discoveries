"""Download continuous BH? data for the scan days and short windows around templates.

Raw miniSEED goes to cache/ (not committed). data/waveform_manifest.json records the
request, the SHA-256 of the raw response bytes and of the decoded integer samples.
Usage: python fetch_waveforms.py days        # continuous scan days
       python fetch_waveforms.py templates   # +-120 s around each template candidate
       python fetch_waveforms.py tails       # last 120 s before each scan window starts
"""
import csv, hashlib, json, os, sys, time
from concurrent.futures import ThreadPoolExecutor
import numpy as np
from obspy import UTCDateTime, read
from obspy.clients.fdsn import Client
import config as C

os.makedirs("cache/days", exist_ok=True)
os.makedirs("cache/templates", exist_ok=True)
os.makedirs("cache/tails", exist_ok=True)


def sample_hash(path):
    st = read(path)
    h = hashlib.sha256()
    for tr in sorted(st, key=lambda t: (t.id, t.stats.starttime)):
        h.update(f"{tr.id}|{tr.stats.starttime}|{tr.stats.sampling_rate}|".encode())
        h.update(np.ascontiguousarray(tr.data, dtype=np.int64).tobytes())
    return h.hexdigest()


def fetch(job):
    path, sta, t0, t1 = job
    if not os.path.exists(path):
        for k in range(5):
            try:
                Client(C.FDSN, timeout=900).get_waveforms(
                    C.NETWORK, sta, "*", "BH?", UTCDateTime(t0), UTCDateTime(t1), filename=path + ".part")
                os.replace(path + ".part", path)
                break
            except Exception as e:
                if "No data" in str(e) or "204" in str(e):
                    return {"file": path, "station": sta, "start": t0, "end": t1, "status": "nodata"}
                time.sleep(10 * (k + 1))
        else:
            return {"file": path, "station": sta, "start": t0, "end": t1, "status": "failed"}
    raw = open(path, "rb").read()
    return {"file": path.replace("\\", "/"), "station": sta, "start": t0, "end": t1, "status": "ok",
            "raw_sha256": hashlib.sha256(raw).hexdigest(), "samples_sha256": sample_hash(path)}


def main(mode):
    jobs = []
    if mode == "days":
        for day in C.SCAN_DAYS:
            t0 = UTCDateTime(day)
            for sta in C.STATIONS:
                jobs.append((f"cache/days/{sta}.{day}.mseed", sta, str(t0), str(t0 + 86400)))
    elif mode == "tails":
        for day in C.PREVIOUS_DAY_TAILS:
            t1 = UTCDateTime(day) + 86400
            for sta in C.STATIONS:
                jobs.append((f"cache/tails/{sta}.{day}.mseed", sta, str(t1 - 120), str(t1)))
    else:
        ids = sorted({r["event_id"] for r in csv.DictReader(open("data/picks.csv"))})
        times = {r["id"]: r["time"] for r in csv.DictReader(open("data/comcat.csv"))}
        for ev in ids:
            t = UTCDateTime(times[ev])
            for sta in C.STATIONS:
                jobs.append((f"cache/templates/{ev}.{sta}.mseed", sta, str(t - 120), str(t + 120)))
    out = []
    with ThreadPoolExecutor(6) as ex:
        for i, r in enumerate(ex.map(fetch, jobs)):
            out.append(r)
            if i % 20 == 0 or r["status"] != "ok":
                print(i, len(jobs), r["file"], r["status"], flush=True)
    man_path = "data/waveform_manifest.json"
    man = json.load(open(man_path)) if os.path.exists(man_path) else {}
    man[mode] = {"fdsn": C.FDSN, "network": C.NETWORK, "channels": "BH?", "files": out}
    json.dump(man, open(man_path, "w", newline=chr(10)), indent=1)
    print(mode, sum(r["status"] == "ok" for r in out), "ok of", len(out))


if __name__ == "__main__":
    main(sys.argv[1])
