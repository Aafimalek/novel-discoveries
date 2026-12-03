"""Prepare deduplicated HD 111232 night means from NASA and two HARPS reductions."""
import argparse
import csv
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path

import numpy as np
from astropy.time import Time

# First date of the new HARPS fibre configuration, see Trifonov et al. (2020).
HARPS_UPGRADE = 2457174.5
VELOCITY_REFERENCE = 104500.
SOURCE_URLS = {
    "nasa-rv-001.tbl": "https://exoplanetarchive.ipac.caltech.edu/data/ExoData/0062/0062534/data/UID_0062534_RVC_001.tbl",
    "nasa-rv-002.tbl": "https://exoplanetarchive.ipac.caltech.edu/data/ExoData/0062/0062534/data/UID_0062534_RVC_002.tbl",
    "eso-harps.csv": "https://doi.org/10.18727/archive/33",
    "harps-serval.tsv": "https://vizier.cfa.harvard.edu/viz-bin/asu-tsv?-source=J%2FA%2BA%2F636%2FA74%2Frvbank&Name=HD111232&-out=Name,BJD,DRVmlcnzp,e_DRVmlcnzp,RVdrsnzp,e_RVdrsnzp,Flag,BJDDRS&-out.max=1000",
}


def nasa_rows(directory):
    rows = []
    for file, name, center in [("nasa-rv-001.tbl", "CORALIE", VELOCITY_REFERENCE),
                               ("nasa-rv-002.tbl", "MIKE", 0.)]:
        for line in (directory/file).read_text(encoding="ascii").splitlines():
            if line.strip() and line.strip()[0].isdigit():
                t, v, error = map(float, line.split()[:3])
                rows.append((name, t, v-center, error))
    return rows


def archive_harps(directory):
    rows = []
    with (directory/"eso-harps.csv").open(newline="", encoding="ascii") as source:
        for row in csv.DictReader(source):
            if row["main_id_simbad"] != "HD 111232" or row["ins_mode"] != "HAM" or row["drs_mask"] != "G2":
                raise ValueError("Unexpected ESO observation selection")
            t, v, err = (float(row[key]) for key in ("drs_bjd", "drs_ccf_rvc", "drs_dvrms"))
            name = "HARPS-pre" if t < HARPS_UPGRADE else "HARPS-post"
            rows.append((name, t, v*1000-VELOCITY_REFERENCE, err))
    return rows


def compare_reductions(directory, drs):
    corrected = []
    for line in (directory/"harps-serval.tsv").read_text(encoding="ascii").splitlines():
        if line.startswith("HD111232"):
            _, t, v, e, _, _, flag, original_time = line.split("\t")
            if int(flag) == 0 and v.strip() and e.strip():
                corrected.append((float(t), float(v), float(e), float(original_time)))
    match = {}
    for t, v, err, original_time in corrected:
        visits = [row for row in drs if abs(row[1]-original_time) < .0001]
        if len(visits) != 1:
            raise ValueError(f"Expected one ESO counterpart to corrected observation {t}")
        name, bjd, original, _ = visits[0]
        if bjd in match:
            raise ValueError("Two corrected rows matched the same archive exposure")
        match[bjd] = (name, original-v, t, v, err)
    offset = {name: float(np.median([row[1] for row in match.values() if row[0] == name]))
              for name in ("HARPS-pre", "HARPS-post")}
    # Apply an empirical zero point to later DRS reductions. Only the overlapping
    # measurements switch reduction, so the same photons never enter a fit twice.
    rows = [(n, match[t][2], match[t][3]+offset[n], match[t][4]) if t in match else
            (n, Time(t, format="jd", scale="utc").tdb.jd, v, e)
            for n, t, v, e in drs]
    return rows, match, offset


def nights(records, destination):
    dates = defaultdict(list)
    for name, t, v, error in records:
        dates[name, int(t)].append((t, v, error))
    with destination.open("w", newline="", encoding="ascii") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("instrument", "bjd", "velocity_m_s", "formal_error_m_s", "exposures"))
        for (name, _), values in sorted(dates.items()):
            t, v, e = np.array(values).T
            weight = 1/e**2
            writer.writerow((name, f"{np.average(t, weights=weight):.9f}",
                             f"{np.average(v, weights=weight):.8f}", f"{1/np.sqrt(weight.sum()):.8f}",
                             len(values)))
    return len(dates)


def prepare(directory, output):
    output.mkdir(parents=True, exist_ok=True)
    older = nasa_rows(directory)
    drs = archive_harps(directory)
    updated, matches, offsets = compare_reductions(directory, drs)
    drs = [(name, Time(t, format="jd", scale="utc").tdb.jd, v, e) for name, t, v, e in drs]
    outcome = {
        "raw_inputs": {name: {"url": url, "sha256": sha256((directory/name).read_bytes()).hexdigest()}
                       for name, url in SOURCE_URLS.items()},
        "archive_harps_exposures": len(drs), "matched_independent_reductions": len(matches),
        "nasa_literature_exposures": len(older), "serval_zero_point_adjustment_m_s": offsets,
        "harps_upgrade_jd": HARPS_UPGRADE, "common_velocity_reference_m_s": VELOCITY_REFERENCE,
    }
    for name, values in (("eso", drs), ("serval", updated)):
        path = output/f"rv-{name}.csv"
        outcome[f"{name}_night_count"] = nights(older+values, path)
        outcome[f"{name}_sha256"] = sha256(path.read_bytes()).hexdigest()
    (output/"rv-sources.json").write_text(json.dumps(outcome, indent=2, sort_keys=True)+"\n",
                                         encoding="ascii", newline="\n")
    print(outcome)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("inputs", type=Path)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    prepare(args.inputs, args.output)
