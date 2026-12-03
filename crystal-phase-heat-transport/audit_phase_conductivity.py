"""Audit matched zincblende and wurtzite conductivity predictions at 300 K."""
import argparse
from collections import Counter
import gzip
from hashlib import file_digest
import json
from pathlib import Path
import re
import tarfile

from bs4 import BeautifulSoup


METHODS = ("RTA", "LBTE")
SETTINGS = ("no_isotopes", "natural_isotopes")
MARGIN = 1.10


def sha256(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def scientific_number(cell):
    math = cell.find("math")
    text = math.get("alttext", "") if math else cell.get_text(strip=True)
    if text.startswith(r"\times"):
        text = cell.contents[0].strip() + text
    match = re.fullmatch(r"(\d+(?:\.\d+)?)(?:\s*\\times\s*10\^\{(-?\d+)\})?", text)
    if match is None:
        raise ValueError(f"Unexpected conductivity: {text!r}")
    coefficient, exponent = match.groups()
    return float(coefficient) * 10 ** int(exponent or 0)


def read_table(document, table_number):
    rows = document.find(id=f"A9.T{table_number}").select("tr")[3:]
    columns = (1, 2, 4, 5, 6, 7) if table_number == 3 else (1, 2, 5, 6, 7, 8)
    compounds = {}
    for row in rows:
        cells = row.find_all(["td", "th"], recursive=False)
        if len(cells) <= max(columns) or not cells[0].get_text(strip=True):
            continue
        compound = cells[0].get_text(strip=True)
        if not re.fullmatch(r"(?:[A-Z][a-z]?){2}", compound) or compound in compounds:
            raise ValueError(f"Invalid or duplicate compound: {compound!r}")
        numbers = [scientific_number(cells[index]) for index in columns]
        if min(numbers) <= 0:
            raise ValueError(f"Nonpositive conductivity for {compound}")
        compounds[compound] = {
            "RTA": dict(zip(("zb", "wz_xx", "wz_zz"), (numbers[0], numbers[2], numbers[3]))),
            "LBTE": dict(zip(("zb", "wz_xx", "wz_zz"), (numbers[1], numbers[4], numbers[5]))),
        }
    if len(compounds) != 33:
        raise ValueError(f"Table {table_number} has {len(compounds)} compounds")
    return compounds


def ranking(ratio, margin):
    if ratio > margin:
        return "wurtzite"
    if ratio < 1 / margin:
        return "zincblende"
    return "near_tie"


def pattern(rankings):
    winners = set(rankings) - {"near_tie"}
    if len(winners) == 2:
        return "reversal"
    if len(set(rankings)) == 1:
        return "all_" + rankings[0]
    return "margin_sensitive"


def read_wigner(path):
    with gzip.open(path, "rt") as stream:
        data = json.load(stream)
    phases = {}
    for index, compound in data["name"].items():
        symmetry = data["symm.no"][index]
        if symmetry not in (186, 216):
            continue
        if data["temperatures"][index] != [300.0]:
            raise ValueError("Expected measurements at 300 K")
        phase = "wz" if symmetry == 186 else "zb"
        key = compound, phase
        if key in phases:
            raise ValueError(f"Duplicate Wigner entry: {key}")
        phases[key] = data["kappa_TOT_ave"][index][0]
    return phases


def read_latex_rows(path, html_source):
    # Parse the source archive independently of the arXiv HTML conversion.
    with tarfile.open(path) as archive:
        stream = archive.extractfile("zb-wz-kappa.tex")
        if stream is None:
            raise ValueError("Missing paper source")
        tex = stream.read().decode("utf-8")
    relevant_tables = re.findall(r"\\caption\{\\label\{table:kappa(?:-isotope)?\}.*?\\end\{tabular\}", tex, re.S)
    if len(relevant_tables) != 2:
        raise ValueError("Expected the two appendix tables in LaTeX")
    matched = Counter()
    for line in "\n".join(relevant_tables).splitlines():
        columns = [item.strip() for item in line.split("&")]
        compound = columns[0]
        if compound not in html_source[SETTINGS[0]] or len(columns) not in (8, 10):
            continue
        no_isotope = len(columns) == 8
        setting = SETTINGS[0] if no_isotope else SETTINGS[1]
        indices = (1, 2, 4, 5, 6, 7) if no_isotope else (1, 2, 5, 6, 7, 8)
        values = []
        for index in indices:
            match = re.match(r"^\$?(\d+(?:\.\d+)?)\$?\\times\s*10\^\{?(-?\d+)\}?", columns[index])
            if match is None:
                raise ValueError(f"Unexpected LaTeX value for {compound}: {columns[index]}")
            coefficient, exponent = match.groups()
            values.append(float(coefficient) * 10 ** int(exponent))
        published = html_source[setting][compound]
        expected = (published["RTA"]["zb"], published["LBTE"]["zb"],
                    published["RTA"]["wz_xx"], published["RTA"]["wz_zz"],
                    published["LBTE"]["wz_xx"], published["LBTE"]["wz_zz"])
        if tuple(values) != expected:
            raise ValueError(f"HTML and LaTeX disagree for {setting}/{compound}: {values} vs {expected}")
        matched[setting, compound] += 1
    if len(matched) != 66 or set(matched.values()) != {1}:
        raise ValueError(f"Expected 66 unique source rows, found {len(matched)}")
    return len(matched)


def audit(html_path, latex_path, wigner_paths):
    document = BeautifulSoup(html_path.read_bytes(), "lxml")
    source = dict(zip(SETTINGS, (read_table(document, 3), read_table(document, 4))))
    if source[SETTINGS[0]].keys() != source[SETTINGS[1]].keys():
        raise ValueError("Tables list different compounds")
    matched_rows = read_latex_rows(latex_path, source)
    wigner = {path.stem.removesuffix(".json"): read_wigner(path) for path in wigner_paths}
    results = {}
    for compound in source[SETTINGS[0]]:
        inputs = {
            f"{setting}_{method}": source[setting][compound][method]
            for setting in SETTINGS
            for method in METHODS
        }
        ratios = {
            comparison: {
                key: ((2 * data["wz_xx"] + data["wz_zz"]) / 3 if comparison == "mean"
                      else data[f"wz_{comparison}"]) / data["zb"]
                for key, data in inputs.items()
            }
            for comparison in ("xx", "zz", "mean")
        }
        conclusions = {
            str(margin): {
                direction: pattern([ranking(ratio, margin) for ratio in values.values()])
                for direction, values in ratios.items()
            }
            for margin in (1.0, 1.05, MARGIN, 1.20)
        }
        wigner_ratios = {
            setting: entries[compound, "wz"] / entries[compound, "zb"]
            for setting, entries in wigner.items()
            if (compound, "wz") in entries and (compound, "zb") in entries
        }
        results[compound] = {
            "conductivity_w_mk": inputs,
            "wz_to_zb_ratios": ratios,
            "patterns": conclusions,
            "wigner_mean_ratios": wigner_ratios,
        }
    summary = {
        str(margin): {
            direction: dict(Counter(record["patterns"][str(margin)][direction]
                                    for record in results.values()))
            for direction in ("xx", "zz", "mean")
        }
        for margin in (1.0, 1.05, MARGIN, 1.20)
    }
    return {
        "inputs_sha256": {p.name: sha256(p) for p in (html_path, latex_path, *wigner_paths)},
        "meaning": "All values are published predictions at 300 K. Wigner comparison uses related PBE force inputs.",
        "latex_rows_matched": matched_rows,
        "wigner_pairs": {
            setting: sum(setting in row["wigner_mean_ratios"] for row in results.values())
            for setting in wigner
        },
        "summary": summary,
        "compounds": results,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("html", type=Path)
    parser.add_argument("latex", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("wigner", type=Path, nargs="+")
    args = parser.parse_args()
    result = audit(args.html, args.latex, args.wigner)
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(result["summary"], indent=2))
    for name, record in result["compounds"].items():
        if "reversal" in record["patterns"][str(MARGIN)].values():
            print(name, record["patterns"][str(MARGIN)], record["wz_to_zb_ratios"], record["wigner_mean_ratios"])


if __name__ == "__main__":
    main()
