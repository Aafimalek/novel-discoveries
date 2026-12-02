"""Look for independent pre-flash NAC coverage at the strongest registered changes."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path

import numpy as np
import requests

from register_nac_local import MOON_RADIUS_M, TARGET


def query(candidate, start, end):
    x, y = candidate["x"], candidate["y"]
    factor = np.pi / 180 * MOON_RADIUS_M
    lon = TARGET[0] + (x - 1200) / (factor * np.cos(np.radians(TARGET[1])))
    lat = TARGET[1] + (1800 - y) / factor
    options = {"query": "product", "target": "moon", "ihid": "LRO", "iid": "LROC", "pt": "CDRNAC4",
               "output": "JSON", "results": "m", "limit": 100, "minobtime": start,
               "maxobtime": end, "loc": "i", "minlat": lat-.003, "maxlat": lat+.003,
               "westernlon": lon%360-.003, "easternlon": lon%360+.003}
    response = requests.get("https://oderest.rsl.wustl.edu/live2", params=options, timeout=60)
    response.raise_for_status()
    blob = response.json()["ODEResults"]
    if str(blob.get("Status", "")).lower() != "success":
        raise ValueError(blob.get("Error"))
    print(f"{x},{y}: ({lat:.5f}, {lon:.5f})", flush=True)
    products = blob.get("Products", {})
    rows = products.get("Product", []) if isinstance(products, dict) else []
    for row in rows if isinstance(rows, list) else [rows]:
        print(row.get("Product_name"), row.get("Observation_time"), row.get("Incidence_angle"),
              row.get("LabelURL"), flush=True)
    return {"nominal_latitude": lat, "nominal_longitude": lon, "x": x, "y": y,
            "query": response.url, "result": blob}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("ranked", type=Path)
    cli.add_argument("output", type=Path)
    cli.add_argument("--start", default="2009-06-30")
    cli.add_argument("--end", default="2017-02-28")
    a = cli.parse_args()
    ranked = json.loads(a.ranked.read_bytes())["ranked_locations"][:2]
    with ThreadPoolExecutor(2) as pool:
        result = list(pool.map(lambda candidate: query(candidate, a.start, a.end), ranked))
    a.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
