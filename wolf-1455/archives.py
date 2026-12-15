"""Recount successful archive searches from their responses. --fetch uses live archives."""

import csv
import io
import sys
import zipfile
from urllib.parse import urlencode
from urllib.request import urlopen


def tap(host, q):
    return (
        host
        + "/sync?"
        + urlencode(
            {
                "REQUEST": "doQuery",
                "LANG": "ADQL",
                "FORMAT": "csv",
                "QUERY": q,
                "MAXREC": 100000,
            }
        )
    )


def urls():
    for inst in ("hires", "kpf", "nirspec", "nirc2", "osiris", "nires", "esi"):
        yield (
            inst + ".csv",
            tap(
                "https://koa.ipac.caltech.edu/TAP",
                f"SELECT top 30 * FROM koa_{inst} where 1=contains(point('ICRS',ra,dec),circle('ICRS',83.7907,-7.4238,0.012))",
            ),
        )
    for cat in (
        "lamost5.data",
        "lamost6.ssa_mrs",
        "lamost6.ssa_lrs",
        "rave.main",
        "rave.dr4",
    ):
        col = "ra,dec" if cat.startswith("lamost6") else "raj2000,dej2000"
        yield (
            "res" + cat + ".csv",
            tap(
                "https://dc.zah.uni-heidelberg.de/tap",
                f"select top 50 * from {cat} where 1=contains(point('ICRS',{col}),circle('ICRS',83.7907,-7.4238,0.006))",
            ),
        )
    for table in ["apogeeStar", "apogeeVisit", "SpecObj"]:
        query = f"select top 20 * from {table} where ra between 83.785 and 83.795 and dec between -7.43 and -7.415"
        yield (
            ("sdss" if table == "SpecObj" else "dr19" + table) + ".csv",
            "https://skyserver.sdss.org/dr19/SkyServerWS/SearchTools/SqlSearch?"
            + urlencode({"cmd": query, "format": "csv"}),
        )
    yield (
        "eso_raw.csv",
        tap(
            "https://archive.eso.org/tap_obs",
            "select top 200 * from dbo.raw where contains(s_region,circle('',83.7907,-7.4238,0.02))=1",
        ),
    )
    q = "SELECT * FROM ivoa.ObsCore WHERE 1=INTERSECTS(s_region,CIRCLE('ICRS',83.7907,-7.4238,0.005)) AND dataproduct_type IN ('spectrum','cube','timeseries')"
    for name, host in [
        ("eso", "https://archive.eso.org/tap_obs"),
        ("cadc", "https://ws.cadc-ccda.hia-iha.nrc-cnrc.gc.ca/argus"),
        ("irsa", "https://irsa.ipac.caltech.edu/TAP"),
    ]:
        yield name + "obs.csv", tap(host, q)


def main():
    live = "--fetch" in sys.argv
    with zipfile.ZipFile("data/searches.zip") as z:
        for file, url in urls():
            if live:
                with urlopen(url, timeout=180) as source:
                    blob = source.read()
            else:
                blob = z.read(file)
            lines = [r for r in io.StringIO(blob.decode()) if not r.startswith("#")]
            reader = csv.DictReader(lines)
            assert len(reader.fieldnames) > 2 and "<" not in lines[0]
            records = list(reader)
            types = sorted({r.get("dataproduct_type", "") for r in records})
            print(file, len(records), *types)
            if not live:
                assert (
                    not records
                    or (file == "cadcobs.csv" and types == ["timeseries"])
                    or (file == "irsaobs.csv" and types == ["cube"])
                )
    print(
        "Archive search complete. Footprints, epochs, access and table selections limit coverage."
    )


if __name__ == "__main__":
    main()
