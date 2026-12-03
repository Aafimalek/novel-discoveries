"""Download the NAC footprint metadata for the vicinity of the 2017 flash."""
import argparse
import json
from pathlib import Path

import requests

URL = "https://oderest.rsl.wustl.edu/live2"
BASE = {"query": "product", "target": "moon", "ihid": "LRO", "iid": "LROC", "pt": "CDRNAC4",
        "output": "JSON", "results": "m", "loc": "f", "minlat": -10.8, "maxlat": -9.8,
        "westernlon": 349.8, "easternlon": 350.8, "limit": 100}


def obtain(start, stop):
    pages = []
    products = {}
    for offset in range(1, 3001, 100):
        params = dict(BASE, minobtime=start, maxobtime=stop, offset=offset)
        response = requests.get(URL, params=params, timeout=(12, 65))
        response.raise_for_status()
        result = response.json()["ODEResults"]
        if result["Status"] != "Success":
            raise RuntimeError(f"ODE response status is {result['Status']}")
        entries = result["Products"]
        rows = entries.get("Product", []) if isinstance(entries, dict) else []
        if isinstance(rows, dict):
            rows = [rows]
        for row in rows:
            if row["Product_name"] in products:
                raise ValueError(f"Duplicate product across pages: {row['Product_name']}")
            products[row["Product_name"]] = row
        pages.append({"query": response.url, "returned": len(rows), "query_summary": result["QuerySummary"]})
        print(start, stop, offset, len(rows), flush=True)
        if len(rows) < BASE["limit"]:
            return {"pages": pages, "products": list(products.values())}
    raise RuntimeError("The archive exceeded the handled page count")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path)
    args = cli.parse_args()
    result = {
        "before": obtain("2009-06-18", "2017-02-28"),
        "after": obtain("2017-03-01", "2026-12-02"),
    }
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
