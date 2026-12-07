"""Check the allowance for a cut and one deletion on every Williams band."""
import hashlib
import json
from fractions import Fraction
from pathlib import Path


def require(ok, context):
    if not ok:
        raise ArithmeticError(context)


def main():
    data = Path(__file__).with_name("williams-middle.json").read_bytes()
    require(hashlib.sha256(data).hexdigest() ==
            "91de4a88faa0d1554069202cee478490c95f3bdfc5d012fd4e51c391f2c0f073",
            "Williams's MIDDLE_CERTIFICATE.json")
    records = json.loads(data)["schedules"]
    margins = []
    for parity, even in [("odd", 0), ("even", 1)]:
        require(records[parity]["unproved_bands"] == [] and
                records[parity]["unproved_lines"] == [], (parity, "unproved entries"))
        rows = records[parity]["bands"]
        require([r["band"] for r in rows] == list(range(24, 1600)), parity)
        for row in rows:
            j = row["band"]
            budget = Fraction(j, 8) - Fraction(1, 151)
            require(budget == Fraction(row["budget"]), (parity, j))
            # floor(d/h) <= floor((j+1)/8) over the closed band.
            charge = 3 * ((j+1)//8 + 2) + 4
            margin = 216 * (budget - Fraction(row["upper"])) - charge
            require(margin >= 0, (parity, j))
            margins.append(margin)
        lines = records[parity]["exceptional_lines"]
        require([(r["slope"], r["intercept"]) for r in lines] ==
                [(2*i, (1+even)*i) for i in (2, 3, 4)], parity)
        for r in lines:
            slope = r["slope"]
            require(r["isolated_intersections"] == [] and r["intercept"] < 216, r)
            require(Fraction(r["generic_budget"]) == slope, r)
            charge = 3 * (slope + 2) + 4
            margin = 216 * (slope - Fraction(r["generic_upper"])) - charge
            require(margin >= 0, (parity, slope))
            margins.append(margin)
    print(f"Verified 3152 bands and 6 lines at every h >= 216; "
          f"minimum spare margin {min(margins)}.")


if __name__ == "__main__":
    main()
