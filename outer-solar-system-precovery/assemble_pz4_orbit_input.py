"""Assemble one fitted candidate and four unused June/July comparison measurements."""
import argparse
import json
from pathlib import Path

from astropy.time import Time


def main(args):
    rows = [json.loads(args.september.read_bytes())]
    dates = ("230615","230716","230728")
    for source in json.loads(args.image_fits.read_bytes()):
        if any(day in source["image"] for day in dates):
            utc = Time(source["archive_mjd"],format="mjd",scale="utc")
            rows.append({"obstime":utc.isot+"Z","stn":"W84","ra":source["ra"],"dec":source["dec"],
                         "rmsra":0.2,"rmsdec":0.2,"image":source["image"]})
    if len(rows)!=5:
        raise ValueError("Unexpected number of archival comparison positions")
    rows.append({"obstime":"2030-08-13T08:00:00.000","stn":"500","timescale":"tdb"})
    args.output.write_text(json.dumps(rows,indent=2)+"\n",encoding="utf-8")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("september","image_fits","output"):
        p.add_argument(name,type=Path)
    main(p.parse_args())
