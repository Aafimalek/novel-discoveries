"""Separate decimal implementation and small exact tests for the two label shuffles."""
import csv
from decimal import Decimal
from itertools import combinations, groupby
from math import comb, isclose
from pathlib import Path
from types import SimpleNamespace
import sys
import unittest

from catalog import concentration, prefix
from speed import slow_tail


def confirm(path):
    with path.open(encoding="utf8") as f:
        raw = sorted(csv.DictReader(f), key=lambda x: (x["event_id"], Decimal(x["sub_num"])))
    signed = []
    rises = []
    for _, rows in groupby(raw, key=lambda x: x["event_id"]):
        e = list(rows)
        if len(e) < 2 or not e[0]["repeater_name"]:
            continue
        if any(r[k] != "0" for r in e for k in ("sidelobe_flag", "excluded_flag")):
            continue
        a = min(e, key=lambda r: Decimal(r["mjd_400"]))
        b = max(e, key=lambda r: Decimal(r["mjd_400"]))
        dt = (Decimal(b["mjd_400"]) - Decimal(a["mjd_400"])) * 86400000
        shift = Decimal(b["peak_freq"]) - Decimal(a["peak_freq"])
        if a["repeater_name"] == "FRB20220912A":
            signed.append(shift / dt)
        if max(Decimal(r["sp_run"]) for r in (a, b)) <= -100 and shift > 0:
            rises.append(a["repeater_name"])
    assert rises == ["FRB20220912A"] * 9
    assert len(signed) == 56 and sum(x > 0 for x in signed) == 15
    assert sum(x < -max(signed) for x in signed) == 25
    print("PASS: decimal reconstruction grouped by event ID")


class Tests(unittest.TestCase):
    def test_permutations(self):
        # Compare three shortcuts to direct enumeration on a tiny survey.
        tags = "aaababbc"
        cases = list(combinations(range(8), 3))
        for observed in ([0, 1, 4], [1, 3, 6], [2, 5, 7]):
            b = [SimpleNamespace(source=t, event=str(i), curvature=8-i,
                                 gap_ms=1, shift=(i+1)*(1 if i in observed else -1))
                 for i, t in enumerate(tags)]
            def length(ids):
                return len(list(next(groupby(tags[i] for i in ids))[1]))
            self.assertTrue(isclose(prefix(b)[1],
                            sum(length(c) >= length(observed) for c in cases)/len(cases)))
            self.assertTrue(isclose(slow_tail(b),
                            sum(sum(c) <= sum(observed) for c in cases)/comb(8, 3)))
            eligible = [c for c in cases if sum(i%2 for i in c) == sum(i%2 for i in observed)]
            self.assertTrue(isclose(concentration(b, lambda p: int(p.event)%2),
                            sum(length(c) == 3 for c in eligible)/len(eligible)))


if __name__ == "__main__":
    confirm(Path(sys.argv.pop(1)) / "cat.csv")
    unittest.main()
