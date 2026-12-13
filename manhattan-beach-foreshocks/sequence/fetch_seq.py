"""Data for the aftershock scan and relocation (sequence/PLAN.md).

python fetch_seq.py catalog    # data/comcat_sequence.csv
python fetch_seq.py stations   # data/stations.txt (SCEDC station service, CI, <= 100 km)
python fetch_seq.py picks      # data/reloc_events.csv, data/reloc_picks.csv (SCEDC QuakeML)
python fetch_seq.py days       # cache/days: continuous BH? for window A at the 8 scan stations
python fetch_seq.py events     # cache/events: HH? event windows at CI stations <= 60 km
Every response is hashed into data/manifest_seq.json. Raw waveforms stay in cache/.
"""
import csv, hashlib, io, json, math, os, sys, time, urllib.request, xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import config_seq as S

HERE = os.path.dirname(os.path.abspath(__file__))
os.chdir(HERE)
sys.path.insert(0, os.path.dirname(HERE))
import config as C  # parent settings: the 8 scan stations and BH channels

NS = {"q": "http://quakeml.org/xmlns/bed/1.2"}
for d in ("data", "cache/days", "cache/events", "cache/xml"):
    os.makedirs(d, exist_ok=True)


def get(url, tries=5):
    for k in range(tries):
        try:
            with urllib.request.urlopen(url, timeout=300) as r:
                return r.status, r.read()
        except urllib.error.HTTPError as e:
            if e.code == 204 or e.code == 404:
                return e.code, b""
            if k == tries - 1:
                raise
        except Exception:
            if k == tries - 1:
                raise
        time.sleep(5 * (k + 1))


def dist_km(la, lo, la0=S.MAINSHOCK_LAT, lo0=S.MAINSHOCK_LON):
    return math.hypot((la - la0) * 111.195, (lo - lo0) * 111.195 * math.cos(math.radians(la0)))


def manifest_update(key, value):
    path = "data/manifest_seq.json"
    man = json.load(open(path)) if os.path.exists(path) else {}
    man[key] = value
    open(path, "w", newline="\n").write(json.dumps(man, indent=1) + "\n")


def sha(b):
    return hashlib.sha256(b).hexdigest()


def catalog():
    url = ("https://earthquake.usgs.gov/fdsnws/event/1/query?format=csv&orderby=time-asc"
           f"&starttime={S.CATALOG_START}&endtime={S.CATALOG_END}"
           f"&latitude={S.MAINSHOCK_LAT}&longitude={S.MAINSHOCK_LON}&maxradiuskm={S.CATALOG_RADIUS_KM}")
    _, raw = get(url)
    raw = raw.replace(b"\r\n", b"\n")
    open("data/comcat_sequence.csv", "wb").write(raw)
    n = raw.count(b"\n") - 1
    assert n < 20000
    manifest_update("catalog", {"url": url, "retrieved_utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
                                "rows": n, "sha256": sha(raw)})
    print(n, "rows")


def regional():
    """Not pre-registered: ComCat within 150 km during window A, to match detections to any catalogued event."""
    url = ("https://earthquake.usgs.gov/fdsnws/event/1/query?format=csv&orderby=time-asc"
           "&starttime=2026-11-28T18:25:00&endtime=2026-12-12T00:05:00"
           f"&latitude={S.MAINSHOCK_LAT}&longitude={S.MAINSHOCK_LON}&maxradiuskm=150")
    _, raw = get(url)
    raw = raw.replace(b"\r\n", b"\n")
    open("data/comcat_regional_A.csv", "wb").write(raw)
    manifest_update("regional", {"url": url, "retrieved_utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
                                 "rows": raw.count(b"\n") - 1, "sha256": sha(raw)})
    print(raw.count(b"\n") - 1, "rows")


def stations():
    url = ("https://service.scedc.caltech.edu/fdsnws/station/1/query?net=CI&level=channel&format=text"
           f"&latitude={S.MAINSHOCK_LAT}&longitude={S.MAINSHOCK_LON}&maxradius={S.PICK_STATION_RADIUS_KM / 111.195:.4f}"
           f"&starttime={S.RELOC_START}&endtime={S.RELOC_END}")
    _, raw = get(url)
    raw = raw.replace(b"\r\n", b"\n")
    open("data/stations.txt", "wb").write(raw)
    manifest_update("stations", {"url": url, "retrieved_utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
                                 "sha256": sha(raw)})
    print(raw.count(b"\n"), "channel lines")


def reloc_events():
    rows = list(csv.DictReader(open("data/comcat_sequence.csv")))
    sel = [r for r in rows if r["net"] == "ci"
           and dist_km(float(r["latitude"]), float(r["longitude"])) <= S.RELOC_RADIUS_KM
           and S.RELOC_DEPTH_KM[0] <= float(r["depth"]) <= S.RELOC_DEPTH_KM[1]
           and S.RELOC_START <= r["time"][:19] < S.RELOC_END]
    return sel


def picks():
    sel = reloc_events()
    sta_ok = set()
    for l in open("data/stations.txt"):
        if l.startswith("#"):
            continue
        p = l.split("|")
        if dist_km(float(p[4]), float(p[5])) <= S.PICK_STATION_RADIUS_KM:
            sta_ok.add(p[1])
    hashes, ev_rows, pk_rows = {}, [], []

    def one(r):
        evid = r["id"][2:]
        path = f"cache/xml/{evid}.xml"
        if not os.path.exists(path):
            _, xml = get(f"https://service.scedc.caltech.edu/fdsnws/event/1/query?eventid={evid}&includearrivals=true")
            open(path, "wb").write(xml)
        return r, open(path, "rb").read()

    with ThreadPoolExecutor(4) as ex:
        for r, xml in ex.map(one, sel):
            hashes[r["id"]] = sha(xml)
            ev = ET.fromstring(xml).find(".//q:event", NS)
            pref = ev.find("q:preferredOriginID", NS).text
            origin = [o for o in ev.findall("q:origin", NS) if o.get("publicID") == pref][0]
            ot = origin.find("q:time/q:value", NS).text
            g = lambda tag: origin.find(f"q:{tag}/q:value", NS).text
            ev_rows.append({"event_id": r["id"], "origin_time": ot, "latitude": g("latitude"), "longitude": g("longitude"),
                            "depth_km": float(g("depth")) / 1000.0, "mag": r["mag"], "magType": r["magType"]})
            pm = {}
            for p in ev.findall("q:pick", NS):
                w = p.find("q:waveformID", NS)
                pm[p.get("publicID")] = (w.get("networkCode"), w.get("stationCode"), w.get("channelCode"),
                                         w.get("locationCode") or "", p.find("q:time/q:value", NS).text)
            for a in origin.findall("q:arrival", NS):
                pk = pm.get(a.find("q:pickID", NS).text)
                tw = a.find("q:timeWeight", NS)
                tw = float(tw.text) if tw is not None else 1.0
                if pk is None or pk[0] != "CI" or pk[1] not in sta_ok or tw <= 0:
                    continue
                pk_rows.append({"event_id": r["id"], "station": pk[1], "channel": pk[2], "location": pk[3],
                                "phase": a.find("q:phase", NS).text, "time": pk[4], "time_weight": tw})
    ev_rows.sort(key=lambda r: r["origin_time"])
    pk_rows.sort(key=lambda r: (r["event_id"], r["station"], r["phase"]))
    for name, rows in (("data/reloc_events.csv", ev_rows), ("data/reloc_picks.csv", pk_rows)):
        with open(name, "w", newline="") as f:
            w = csv.DictWriter(f, fieldnames=list(rows[0].keys()), lineterminator="\n")
            w.writeheader(); w.writerows(rows)
    manifest_update("picks", {"url_template": "https://service.scedc.caltech.edu/fdsnws/event/1/query?eventid={}&includearrivals=true",
                              "retrieved_utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
                              "events": len(ev_rows), "picks": len(pk_rows), "quakeml_sha256": hashes})
    print(len(ev_rows), "events,", len(pk_rows), "picks")


def fetch_waveform(job):
    path, sta, cha, t0, t1 = job
    url = ("https://service.scedc.caltech.edu/fdsnws/dataselect/1/query?net=CI"
           f"&sta={sta}&cha={cha}&starttime={t0}&endtime={t1}")
    if not os.path.exists(path):
        code, raw = get(url)
        if code != 200:
            return {"file": path, "url": url, "status": f"http {code}"}
        open(path + ".part", "wb").write(raw)
        os.replace(path + ".part", path)
    raw = open(path, "rb").read()
    return {"file": path, "url": url, "status": "ok", "sha256": sha(raw)}


def iso(t):
    return t.strftime("%Y-%m-%dT%H:%M:%S.%f")[:23]


def days():
    from datetime import timedelta
    jobs = []
    for day in S.A_DAYS:
        t0 = datetime.fromisoformat(day).replace(tzinfo=timezone.utc)
        for sta in C.STATIONS:
            jobs.append((f"cache/days/{sta}.{day}.mseed", sta, "BH?", iso(t0), iso(t0 + timedelta(days=1))))
    t = datetime.fromisoformat(S.A_PREV_TAIL).replace(tzinfo=timezone.utc) + timedelta(days=1)
    t2 = datetime.fromisoformat(S.A_NEXT_TAIL).replace(tzinfo=timezone.utc)
    for sta in C.STATIONS:
        jobs.append((f"cache/days/{sta}.{S.A_PREV_TAIL}.tail.mseed", sta, "BH?", iso(t - timedelta(seconds=120)), iso(t)))
        jobs.append((f"cache/days/{sta}.{S.A_NEXT_TAIL}.head.mseed", sta, "BH?", iso(t2), iso(t2 + timedelta(seconds=120))))
    out = []
    with ThreadPoolExecutor(6) as ex:
        for i, r in enumerate(ex.map(fetch_waveform, jobs)):
            out.append(r)
            if i % 20 == 0 or r["status"] != "ok":
                print(i, len(jobs), r["file"], r["status"], flush=True)
    manifest_update("days", out)
    print("days", sum(r["status"] == "ok" for r in out), "of", len(out))


def events():
    from datetime import timedelta
    sta_cc = sorted({l.split("|")[1] for l in open("data/stations.txt") if not l.startswith("#")
                     and l.split("|")[3].startswith("HH")
                     and dist_km(float(l.split("|")[4]), float(l.split("|")[5])) <= S.CC_STATION_RADIUS_KM})
    jobs = []
    for r in csv.DictReader(open("data/reloc_events.csv")):
        t = datetime.fromisoformat(r["origin_time"].rstrip("Z")).replace(tzinfo=timezone.utc)
        jobs.append((f"cache/events/{r['event_id']}.mseed", ",".join(sta_cc), S.CC_CHANNELS,
                     iso(t + timedelta(seconds=S.CC_WINDOW[0])), iso(t + timedelta(seconds=S.CC_WINDOW[1]))))
    out = []
    with ThreadPoolExecutor(4) as ex:
        for i, r in enumerate(ex.map(fetch_waveform, jobs)):
            out.append(r)
            if i % 20 == 0 or r["status"] != "ok":
                print(i, len(jobs), r["file"], r["status"], flush=True)
    manifest_update("events", {"stations": sta_cc, "files": out})
    print("events", sum(r["status"] == "ok" for r in out), "of", len(out), "stations", len(sta_cc))


if __name__ == "__main__":
    {"catalog": catalog, "regional": regional, "stations": stations, "picks": picks, "days": days, "events": events}[sys.argv[1]]()
