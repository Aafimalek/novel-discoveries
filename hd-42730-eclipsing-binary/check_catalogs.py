#!/usr/bin/env python3
"""Novelty and contamination checks for HD 42730 = TIC 37500943 = Gaia DR3 2897640406834644736.

Queries public catalogs (VizieR mirror at CfA, SIMBAD mirror at CfA, ExoFOP-TESS) and prints what is
found within 60 arcsec (variability / eclipsing-binary catalogs) or 126 arcsec (Gaia neighbours).
Catalogs change over time, so the output records the query date.
Usage: python3 check_catalogs.py > results/catalog_checks.txt
"""
import subprocess, datetime, csv, io

RA, DEC, TIC, GAIA = 92.77275, -28.80532, 37500943, "2897640406834644736"
VZ = "https://vizier.cfa.harvard.edu/viz-bin/asu-tsv"


def get(url):
    p = subprocess.run(["curl", "-sS", "-m", "90", "-L", url], capture_output=True, text=True)
    if p.returncode != 0:
        raise RuntimeError(f"query failed: {url}\n{p.stderr}")
    return p.stdout


def rows(tsv):
    lines = [l for l in tsv.splitlines() if l and not l.startswith("#")]
    return lines[3:] if len(lines) >= 3 else []


print(f"query date (UTC): {datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds')}")
print(f"target: HD 42730 = TIC {TIC} = Gaia DR3 {GAIA}, RA {RA}, Dec {DEC}\n")

cats = [
    ("B/vsx/vsx", "AAVSO VSX variable star index"),
    ("I/358/vclassre", "Gaia DR3 variability classifications"),
    ("I/358/veb", "Gaia DR3 eclipsing binaries"),
    ("J/ApJS/258/16/tess-ebs", "TESS EB catalog, sectors 1-26 (Prsa+ 2022)"),
    ("J/ApJS/279/50/table3", "TESS Ten Thousand EB catalog, new EBs (Kostov+ 2025)"),
    ("J/ApJS/279/50/table4", "TESS Ten Thousand EB catalog, known EBs (Kostov+ 2025)"),
    ("J/ApJS/279/50/table5", "TESS Ten Thousand EB catalog, table 5 (Kostov+ 2025)"),
    ("J/ApJS/279/50/table2", "TESS Ten Thousand: ~900k unvetted eclipse-like targets (Kostov+ 2025)"),
    ("II/366/catv2021", "ASAS-SN variable stars (Jayasinghe+ 2018-2021)"),
    ("J/ApJS/249/18/table2", "ZTF periodic variables (Chen+ 2020)"),
    ("J/AJ/156/241/table4", "ATLAS variables (Heinze+ 2018)"),
]
print("== variability / eclipsing-binary catalogs, cone radius 60 arcsec")
for cat, name in cats:
    r = rows(get(f"{VZ}?-source={cat}&-c={RA}%20{DEC:+}&-c.rs=60&-out.max=50&-out.add=_r"))
    print(f"{cat:28s} {name}: {len(r)} row(s)")
    for line in r:
        print("    " + " | ".join(x.strip() for x in line.split("\t"))[:220])

print("\n== Gaia DR3 non-single-star orbit for this source (I/357/tbosb2)")
for line in rows(get(f"{VZ}?-source=I/357/tbosb2&Source={GAIA}")):
    print("    " + " | ".join(x.strip() for x in line.split("\t")))

print("\n== Gaia DR3 sources within 126 arcsec (6 TESS pixels) with G < 17")
for line in rows(get(f"{VZ}?-source=I/355/gaiadr3&-c={RA}%20{DEC:+}&-c.rs=126&-out=Source,Gmag,RPmag,Plx,RUWE&-out.add=_r&-sort=_r&Gmag=%3C17")):
    print("    " + " | ".join(x.strip() for x in line.split("\t")))

print("\n== SIMBAD (CfA mirror) basic record")
s = get("https://simbad.cfa.harvard.edu/simbad/sim-id?Ident=HD%2042730&output.format=ASCII")
for line in s.splitlines():
    if line.startswith(("Object", "Spectral type", "Flux V", "Parallax")):
        print("    " + line.strip())

print("\n== ExoFOP-TESS TOI and CTOI lists (by TIC ID)")
for kind, url in (("TOI", "https://exofop.ipac.caltech.edu/tess/download_toi.php?sort=toi&output=csv"),
                  ("CTOI", "https://exofop.ipac.caltech.edu/tess/download_ctoi.php?sort=ctoi&output=csv")):
    txt = get(url)
    hits = [r for r in csv.DictReader(io.StringIO(txt)) if r.get("TIC ID", "").strip() == str(TIC)]
    n = sum(1 for _ in csv.DictReader(io.StringIO(txt)))
    print(f"    {kind}: {len(hits)} entries for TIC {TIC} (list has {n} rows)")
