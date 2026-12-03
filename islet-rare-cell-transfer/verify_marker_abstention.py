"""Verify baseline and abstention counts in the saved two-cohort result."""
import argparse
import json
from math import isclose
from pathlib import Path


def verify(path):
    data = json.loads(path.read_bytes())
    assert data["minimum_distinct_expressed_markers"] == 2
    assert data["markers"] == ["Alas2", "Gypa", "Slc4a1", "Epb42", "Klf1"]
    expected = {"mouse_cell_atlas": (258,220,2,3130), "tabula_muris": (179,11,3,1371)}
    for name, keycounts in expected.items():
        cohort = data["cohorts"][name]
        assert cohort["missing_marker_columns"] == (["Epb42"] if name == "tabula_muris" else [])
        base, after = cohort["baseline"], cohort["with_abstention"]
        assert tuple(base[key] for key in ("tp","fp","fn","tn")) == keycounts
        for row in (base,after):
            assert sum(row[key] for key in ("tp","fp","fn","tn")) == cohort["n_eligible"]
            assert row["tp"]+row["fn"] == base["tp"]+base["fn"]
            assert isclose(row["precision"],row["tp"]/(row["tp"]+row["fp"]))
            assert isclose(row["recall"],row["tp"]/(row["tp"]+row["fn"]))
        tp_lost = base["tp"]-after["tp"]
        fp_removed = base["fp"]-after["fp"]
        assert tp_lost>=0 and fp_removed>=0
        assert tp_lost+fp_removed == sum(cohort["abstentions_among_acinar_calls_by_reference_label"].values())
        for key, lost, n_base in (("reference_acinar",tp_lost,base["tp"]),("reference_other",fp_removed,base["fp"])):
            hist = cohort["marker_detection_among_called_cells"][key]
            assert sum(hist) == n_base and sum(hist[2:]) == lost
        print(f"{name}: {fp_removed} extra calls flagged, {tp_lost} correct calls flagged, "
              f"precision {base['precision']:.1%} -> {after['precision']:.1%}; "
              f"recall {base['recall']:.1%} -> {after['recall']:.1%}.")
    mca = data["cohorts"]["mouse_cell_atlas"]
    assert mca["reference_erythroblast_cells"] == 817
    assert mca["reference_erythroblast_acinar_calls_flagged"] == sum(
        n for label,n in mca["abstentions_among_acinar_calls_by_reference_label"].items()
        if label.startswith("Erythroblast_"))


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("results",type=Path)
    verify(p.parse_args().results)
