"""Compare matched acinar classifiers at a common reference-label prevalence."""
import argparse
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path

PREVALENCES = (Fraction(1, 100), Fraction(1, 20), Fraction(1, 10))


def rates(row):
    tp, fp, fn, tn = [row[name] for name in ("tp", "fp", "fn", "tn")]
    return Fraction(tp, tp+fn), Fraction(fp, fp+tn)


def precision(tpr, fpr, prevalence):
    true = prevalence * tpr
    return true / (true + (1-prevalence) * fpr)


def summary(models):
    results = {}
    for name, counts in models.items():
        tp, fp, fn, tn = [counts[k] for k in ("tp", "fp", "fn", "tn")]
        tpr, fpr = rates(counts)
        results[name] = {"tp": tp, "fp": fp, "fn": fn, "tn": tn,
                         "sensitivity": float(tpr), "false_positive_rate": float(fpr),
                         "precision_by_prevalence": {str(p): float(precision(tpr, fpr, p))
                                                     for p in PREVALENCES}}
    pairwise = {}
    for (name_a, counts_a), (name_b, counts_b) in combinations(models.items(), 2):
        ta, fa = rates(counts_a)
        tb, fb = rates(counts_b)
        determinant = ta*fb - tb*fa
        winner = name_a if determinant > 0 else name_b if determinant < 0 else "tie"
        if ta >= tb and fa <= fb and (ta > tb or fa < fb):
            dominance = name_a
        elif tb >= ta and fb <= fa and (tb > ta or fb < fa):
            dominance = name_b
        else:
            dominance = None
        pairwise[f"{name_a}_vs_{name_b}"] = {"higher_precision_all_common_prevalences": winner,
                                            "sensitivity_fpr_dominance": dominance}
    return {"methods": results, "pairwise": pairwise}


def run(veto, centroid, output):
    left, right = veto.read_bytes(), centroid.read_bytes()
    study, comparator = json.loads(left), json.loads(right)
    if study["input_sha256"] != comparator["input_sha256"]:
        raise ValueError("The cohorts or reference label inputs differ")
    cohorts = {}
    for name, row in study["cohorts"].items():
        methods = {"baseline": row["baseline"], "expanded": row["expanded"],
                   "centroid": comparator["cohorts"][name]}
        totals = {(m["tp"]+m["fn"], m["fp"]+m["tn"]) for m in methods.values()}
        if len(totals) != 1:
            raise ValueError(f"The methods do not evaluate the same counts in {name}")
        cohorts[name] = summary(methods)
        print(name, {m: round(vals["precision_by_prevalence"]["1/100"], 4)
                     for m, vals in cohorts[name]["methods"].items()}, cohorts[name]["pairwise"], flush=True)
    result = {"source_sha256": {veto.name: sha256(left).hexdigest(), centroid.name: sha256(right).hexdigest()},
              "cohorts": cohorts}
    output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("veto", "centroid", "output"):
        cli.add_argument(name, type=Path)
    args = cli.parse_args()
    run(args.veto, args.centroid, args.output)
