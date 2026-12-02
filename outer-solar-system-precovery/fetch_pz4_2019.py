"""Fetch WCS-checked DECam science detector images for six 2019 archival pointings."""
from concurrent.futures import ThreadPoolExecutor
import csv
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import re
import warnings

from astropy.io import fits
from astropy.wcs import WCS
import requests


ARCHIVE = "https://astroarchive.noirlab.edu/api"


def fetch(root, row):
    image,md5 = row["Image"].split()
    stem = image.removesuffix(".fits.fz")
    coord = (float(row["Object_RA"]),float(row["Object_Dec"]))
    entry={"image":image,"mjd_at_midpoint":float(row["MJD"]),"cadc_ra_dec_deg":coord,
           "filter":row["Filter"],"archive_md5":md5,"attempts":[]}
    try:
        q=requests.get(ARCHIVE+"/sia/vohdu",params={"POS":f"{coord[0]},{coord[1]}",
                    "SIZE":.03,"VERB":3,"format":"json"},timeout=(10,25))
        q.raise_for_status()
        records=q.json()
        cache=root/f"vohdu-{stem}.json"
        cache.write_bytes(q.content)
        found=[v for v in records if v.get("md5sum")==md5 and v.get("prod_type")=="image"]
        if not found:
            entry["error"]="The product is absent from the detector search at this position"
            return entry
        nearby=list(dict.fromkeys(v["hdu_idx"]+d for v in found for d in (1,0,-1,2,-2)))
        for idx in nearby:
            url=f"{ARCHIVE}/retrieve/{md5}/?hdus=0,{idx}"
            r=requests.get(url,timeout=(10,35))
            if not r.ok or not r.content.startswith(b"SIMPLE"):
                entry["attempts"].append({"hdu":idx,"http":r.status_code})
                continue
            with fits.open(BytesIO(r.content)) as h,warnings.catch_warnings():
                warnings.simplefilter("ignore")
                if len(h)<2 or h[1].data is None:
                    continue
                w=WCS(h[1].header).celestial
                x,y=map(float,w.world_to_pixel_values(*coord))
                ny,nx=h[1].data.shape
                checked={"hdu":idx,"x":x,"y":y,"ccd":h[1].header.get("CCDNUM")}
                entry["attempts"].append(checked)
                if not (45 < x < nx-45 and 45 < y < ny-45):
                    continue
                out=root/f"pz4-{stem}-hdu{idx}.fits"
                out.write_bytes(r.content)
                entry.update(file=out.name,url=url,sha256=sha256(r.content).hexdigest(),detector=checked)
                break
    except (requests.RequestException, ValueError) as err:
        entry["error"]=str(err)
    print(stem,entry.get("file",entry.get("error",entry["attempts"])),flush=True)
    return entry


if __name__=="__main__":
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("root",type=Path)
    args=p.parse_args()
    with (args.root/"cadc-2016-01-01-2019-12-31.tsv").open(encoding="utf-8") as f:
        rows=[r for r in csv.DictReader(f,delimiter="\t") if re.match(r"c4d_19\d+_\d+_ooi_.*_v1",r["Image"])]
    with ThreadPoolExecutor(3) as pool:
        reports=list(pool.map(lambda row: fetch(args.root,row),rows))
    (args.root/"decam-2019-manifest.json").write_text(json.dumps(reports,indent=2)+"\n",encoding="utf-8")
