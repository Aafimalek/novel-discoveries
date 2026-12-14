"""Freeze the ComCat catalogue and the SCEDC phase picks used to build templates.

Writes data/comcat.csv, data/picks.csv and data/catalog_manifest.json.
Standard library only.
"""
import csv, gzip, hashlib, io, json, math, time, urllib.request, xml.etree.ElementTree as ET
from datetime import datetime, timezone
import config as C

COMCAT = ("https://earthquake.usgs.gov/fdsnws/event/1/query?format=csv&orderby=time-asc"
          f"&starttime={C.CATALOG_START}&endtime={C.CATALOG_END}"
          f"&latitude={C.MAINSHOCK_LAT}&longitude={C.MAINSHOCK_LON}&maxradiuskm={C.CATALOG_RADIUS_KM}")
SCEDC_EVENT = "https://service.scedc.caltech.edu/fdsnws/event/1/query?eventid={}&includearrivals=true"
NS = {"q": "http://quakeml.org/xmlns/bed/1.2"}


def get(url, tries=4):
    for k in range(tries):
        try:
            with urllib.request.urlopen(url, timeout=120) as r:
                return r.read()
        except Exception as e:  # network hiccup
            if k == tries - 1:
                raise
            time.sleep(5 * (k + 1))


def dist_km(la, lo):
    return math.hypot((la - C.MAINSHOCK_LAT) * 111.195,
                      (lo - C.MAINSHOCK_LON) * 111.195 * math.cos(math.radians(C.MAINSHOCK_LAT)))


def main():
    retrieved = datetime.now(timezone.utc).isoformat(timespec="seconds")
    raw = get(COMCAT)
    open("data/comcat.csv", "wb").write(raw)
    rows = list(csv.DictReader(io.StringIO(raw.decode())))
    assert len(rows) < 20000, "ComCat cap reached; split the query"
    cand = [r for r in rows
            if r["net"] == "ci"
            and dist_km(float(r["latitude"]), float(r["longitude"])) <= C.TEMPLATE_RADIUS_KM
            and C.TEMPLATE_DEPTH_KM[0] <= float(r["depth"]) <= C.TEMPLATE_DEPTH_KM[1]
            and C.TEMPLATE_START <= r["time"][:19] < C.TEMPLATE_END]
    stations = set(C.STATIONS)
    picks, xml_hashes = [], {}
    for r in cand:
        evid = r["id"][2:]
        xml = get(SCEDC_EVENT.format(evid))
        xml_hashes[r["id"]] = hashlib.sha256(xml).hexdigest()
        root = ET.fromstring(xml)
        ev = root.find(".//q:event", NS)
        pref = ev.find("q:preferredOriginID", NS).text
        pickmap = {}
        for p in ev.findall("q:pick", NS):
            w = p.find("q:waveformID", NS)
            pickmap[p.get("publicID")] = (w.get("networkCode"), w.get("stationCode"),
                                          w.get("channelCode"), p.find("q:time/q:value", NS).text)
        origin = [o for o in ev.findall("q:origin", NS) if o.get("publicID") == pref][0]
        for a in origin.findall("q:arrival", NS):
            pk = pickmap.get(a.find("q:pickID", NS).text)
            if pk is None or pk[0] != C.NETWORK or pk[1] not in stations:
                continue
            phase = a.find("q:phase", NS).text
            picks.append({"event_id": r["id"], "station": pk[1], "channel": pk[2],
                          "phase": phase, "time": pk[3]})
        time.sleep(0.2)
    with open("data/picks.csv", "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=["event_id", "station", "channel", "phase", "time"], lineterminator="\n")
        w.writeheader(); w.writerows(picks)
    manifest = {
        "retrieved_utc": retrieved,
        "comcat_url": COMCAT,
        "comcat_rows": len(rows),
        "comcat_sha256": hashlib.sha256(raw).hexdigest(),
        "scedc_event_url_template": SCEDC_EVENT,
        "template_candidates": len(cand),
        "scedc_quakeml_sha256": xml_hashes,
        "picks_rows": len(picks),
        "picks_sha256": hashlib.sha256(open("data/picks.csv", "rb").read()).hexdigest(),
    }
    open("data/catalog_manifest.json", "w", newline="\n").write(json.dumps(manifest, indent=1) + "\n")
    print(f"{len(rows)} ComCat rows, {len(cand)} template candidates, {len(picks)} picks")


if __name__ == "__main__":
    main()
