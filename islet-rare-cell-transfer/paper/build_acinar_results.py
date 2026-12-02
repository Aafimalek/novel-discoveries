"""Verify the recorded class-expansion comparison and generate the LaTeX values."""
import argparse
import json
from math import isclose
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]


def read(name):
    return json.loads((ROOT / name).read_bytes())


def score(values):
    tp, fp, fn, tn = (int(values[key]) for key in ("tp", "fp", "fn", "tn"))
    assert min(tp, fp, fn, tn) >= 0
    assert isclose(values["precision"], tp / (tp + fp), rel_tol=1e-12)
    assert isclose(values["recall"], tp / (tp + fn), rel_tol=1e-12)
    return tp, fp, fn, tn


def pct(value):
    return f"{value:.1%}".replace("%", r"\%")


def macros():
    cohort_doc = read("acinar-cohort-comparison.json")
    primary = cohort_doc["balanced_logistic"]
    assert cohort_doc["mouse_cell_atlas_erythroblast_false_positives"] == 211
    marker = read("erythroid-abstention-results.json")
    extension = read("expanded-erythroid-results.json")
    donors = extension["aorta_erythrocyte_counts_by_mouse"]
    overlap = extension["overlap_between_tabula_aorta_and_pancreas_mice"]
    assert len(donors) == 6 and len(overlap) == 4 and set(overlap) < donors.keys()
    assert sum(donors.values()) == extension["aorta_erythrocytes"] == 91
    assert extension["islet_training_cells"] == 15116
    assert extension["seeded_target_cells_in_training"] is False
    aorta_hash = "6fefc93e97c39d3ce7a9c141dc4f54a18b481dacad96b0101a7284b3ce3daeca"
    assert extension["input_sha256"]["aorta"] == aorta_hash
    rows = []
    for name, key in (("8-16wNOD", "nod"), ("Tabula Muris pancreas", "tabula_muris"),
                      ("Mouse Cell Atlas pancreas", "mouse_cell_atlas")):
        metrics = primary[key]
        tp, fp, fn, tn = score(metrics)
        rows.append(f"{name} & {tp+fn:,} / {tp+fp+fn+tn:,} & {tp} / {tp+fp} & "
                    f"{pct(metrics['precision'])} & {pct(metrics['recall'])}" + r"\\")
    cohorts = extension["cohorts"]
    for key, cohort in cohorts.items():
        base, expanded = (score(cohort[name]) for name in ("baseline", "expanded"))
        assert sum(base) == sum(expanded) == sum(score(primary[key]))
        assert base[0] + base[2] == expanded[0] + expanded[2]
        assert cohort["feature_count"] == 700
        for name in ("baseline", "expanded"):
            metrics = cohort[name]
            assert sum(metrics["extra_calls_by_reference_label"].values()) == metrics["fp"]
    mca, tabula = (cohorts[key] for key in ("mouse_cell_atlas", "tabula_muris"))
    before, after = (mca[key] for key in ("baseline", "expanded"))
    tab_before, tab_after = (tabula[key] for key in ("baseline", "expanded"))
    erythroblasts = [sum(count for label, count in record["extra_calls_by_reference_label"].items()
                        if label.startswith("Erythroblast")) for record in (before, after)]
    assert (before["fp"], after["fp"], before["tp"], after["tp"], *erythroblasts) == (213, 135, 258, 258, 203, 127)
    assert (tab_before["fp"], tab_after["fp"], tab_before["tp"], tab_after["tp"]) == (11, 9, 179, 179)
    assert marker
    senis = read("senis-acinar-results.json")["cohorts"]
    drop_before, drop_after = [score(senis["droplet"]["metrics"][key])
                              for key in ("baseline", "expanded")]
    facs_before, facs_after = [score(senis["facs"]["metrics"][key])
                              for key in ("baseline", "expanded")]
    assert (drop_before[:3], drop_after[:3]) == ((2141, 184, 0), (2141, 185, 0))
    assert (facs_before[:3], facs_after[:3]) == ((376, 12, 9), (365, 9, 20))
    new = read("senis-paired-calls.json")
    assert new["input_sha256"] == read("senis-acinar-results.json")["input_sha256"]
    for assay, cohort in new["cohorts"].items():
        donors = cohort["metrics"]["by_donor"]
        assert len(donors) == len(cohort["cells_by_donor"])
        for method in ("baseline", "expanded"):
            for key in ("tp", "fp", "fn", "tn"):
                assert sum(row[method][key] for row in donors.values()) == senis[assay]["metrics"][method][key]
    facs = new["cohorts"]["facs"]["metrics"]["by_donor"]
    paired = [row["paired_call_changes"] for row in facs.values()]
    gains = sum(row["reference_acinar_gained"] for row in paired)
    losses = [row["reference_acinar_lost"] for row in paired]
    assert gains == 0
    assert sorted(losses) == [0, 0, 0, facs_before[0]-facs_after[0]]
    fixed = read("standardized-prevalence-results.json")["cohorts"]
    mca_fixed = fixed["mouse_cell_atlas"]["methods"]
    return {
        "BaselineRows": "\n".join(rows),
        "ExpansionAbstract": (
            f"Adding an erythrocyte training class raised Mouse Cell Atlas precision from "
            f"{pct(before['precision'])} to {pct(after['precision'])} in a matched comparison, "
            f"with {after['tp']} correct calls in each fit. In an older-mouse FACS cohort, expansion lost {facs_before[0] - facs_after[0]} correct calls."
        ),
        "SenisMethods": (
            r"We also tested Tabula Muris Senis~\cite{senis} pancreas cells from mice aged 18--30 months, "
            f"using {sum(drop_before):,} droplet and {sum(facs_before):,} FACS profiles. "
            f"The retained mice shared no donors with aorta training."
        ),
        "SenisResult": (
            f"In Senis droplet, both fits recovered all {drop_after[0]:,} acinar cells "
            f"and expansion added one extra call. In Senis FACS, correct calls fell from "
            f"{facs_before[0]} to {facs_after[0]} out of {facs_after[0]+facs_after[2]}."
        ),
        "DonorAndPrevalence": (
            f"All {max(losses)} lost correct FACS calls came from one of {len(facs)} older mice and changed to erythrocyte. No labeled acinar cell was newly recovered. "
            r"Applying the measured rates to a common reference prevalence of 1\%, predicted MCA "
            f"precision rose from {pct(mca_fixed['baseline']['precision_by_prevalence']['1/100'])} "
            f"to {pct(mca_fixed['expanded']['precision_by_prevalence']['1/100'])}. "
            "That standardization holds sensitivity and the false-positive rate fixed within each cohort. "
            "The reference prevalence alone does not explain the difference between models."
        ),
        "ExpansionMethods": (
            f"In an exploratory follow-up, we trained an additional erythrocyte class using "
            f"{extension['aorta_erythrocytes']} Tabula Muris FACS aorta cells from six mice. "
            f"Within each test cohort, both models used the same 700 features and the same islet "
            f"training cells. The comparison used the common gene intersection across the islet "
            f"atlas, aorta and the test assay. All {len(overlap)} Tabula Muris pancreas donors "
            f"also provided aorta training cells. MCA came from a separate study."
        ),
        "ExpansionResult": (
            f"In MCA, the added class reduced extra acinar calls from {before['fp']} to {after['fp']} "
            f"and extra acinar calls with erythroblast reference labels from "
            f"{erythroblasts[0]} to {erythroblasts[1]}. Precision rose from "
            f"{pct(before['precision'])} to {pct(after['precision'])} at {pct(after['recall'])} recall. "
            f"One originally correct acinar call changed to erythrocyte, with no net change in the "
            f"number of correct acinar calls. In Tabula Muris pancreas, extra calls fell from "
            f"{tab_before['fp']} to {tab_after['fp']}, with {tab_after['tp']} correct calls in both fits. "
            f"We evaluated this follow-up on the MCA cohort that motivated it."
        ),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check the recorded source instead of rewriting it")
    args = parser.parse_args()
    generated = "".join("\\newcommand{\\" + key + "}{%\n" + value + "\n}\n" for key, value in macros().items())
    path = ROOT / "paper" / "acinar-results.tex"
    if args.check:
        if path.read_text(encoding="utf-8") != generated:
            raise SystemExit("TeX values differ from the verified results files")
        print("Acinar class-expansion comparison and TeX values verified")
    else:
        path.write_text(generated, encoding="utf-8", newline="\n")
