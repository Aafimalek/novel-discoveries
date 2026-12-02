"""Download a static Pan-STARRS reference and pipeline quality mask for each 2019 detector."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path

from astropy.table import Table
import requests


NOIRLAB = "https://astroarchive.noirlab.edu/api"
PS1 = "https://ps1images.stsci.edu/cgi-bin"


def output(response, filename, root):
    response.raise_for_status()
    if not response.content.startswith(b"SIMPLE"):
        raise ValueError(f"Unexpected imagery response for {filename}")
    (root/filename).write_bytes(response.content)
    return {"file":filename,"url":response.url,"sha256":sha256(response.content).hexdigest()}


def retrieve(root, row, scored):
    stamp=row["image"].split("_ooi_")[0]
    ra,dec=scored["prediction_ra_dec_deg"]
    band=row["filter"]
    result={"image":row["image"],"band":band}
    try:
        files=requests.get(PS1+"/ps1filenames.py",params={"ra":ra,"dec":dec,"filters":band,"type":"stack"},
                           timeout=(10,30))
        files.raise_for_status()
        listing=Table.read(files.text,format="ascii")
        if len(listing)==0:
            raise ValueError("No PS1 stack")
        cutout=requests.get(PS1+"/fitscut.cgi",params={"ra":ra,"dec":dec,"size":743,"format":"fits",
                              "red":str(listing[0]["filename"])},timeout=(10,40))
        result["ps1"]=output(cutout,stamp+"-ps1.fits",root)
    except (requests.RequestException,ValueError) as e:
        result["ps1_error"]=str(e)
    try:
        query={"outfields":["archive_filename","md5sum","proc_type","prod_type"],
               "search":[["archive_filename",stamp,"contains"]]}
        metadata=requests.post(NOIRLAB+"/adv_search/find/",params={"limit":50},json=query,timeout=(10,22))
        metadata.raise_for_status()
        suffix=row["image"].split("_ooi_")[1]
        masks=[r for r in metadata.json()[1:] if r["archive_filename"].endswith(stamp+"_ood_"+suffix)]
        if len(masks)!=1:
            raise ValueError(f"Expected one matching quality product, got {len(masks)}")
        url=f"{NOIRLAB}/retrieve/{masks[0]['md5sum']}/?hdus=0,{row['detector']['hdu']}"
        result["mask"]=output(requests.get(url,timeout=(10,30)),stamp+"-mask.fits",root)
    except (requests.RequestException,ValueError) as e:
        result["mask_error"]=str(e)
    print(result,flush=True)
    return result


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("root",type=Path)
    root=p.parse_args().root
    manifest=json.loads((root/"decam-2019-manifest.json").read_bytes())
    scored={r["image"]:r for r in json.loads((root/"decam-2019-screen.json").read_bytes())["images"]}
    with ThreadPoolExecutor(3) as pool:
        rows=list(pool.map(lambda r:retrieve(root,r,scored[r["image"]]),[r for r in manifest if r["image"] in scored]))
    (root/"decam-2019-validation-manifest.json").write_text(json.dumps(rows,indent=2)+"\n",encoding="utf-8")
