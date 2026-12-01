"""Exact grouping of unit-separation rows for a normalized close triple."""
from collections import defaultdict
from itertools import product


DIGITS = (-1, 0, 1)
THRESHOLD = {0: 3, 1: 3, 2: 2, 3: 1}
TOP_EQUALITIES = {
    ((0,) * 6 + (1, -1, 0), -1), ((0,) * 6 + (-1, 1, 0), 1),
    ((0,) * 6 + (0, -1, 1), 1), ((0,) * 6 + (0, 1, -1), -1),
}


def supported(model):
    return (model["branch"] == "close" and
            TOP_EQUALITIES <= {(tuple(row), rhs) for row, rhs in model["rows"]})


def normalized(form):
    return next((entry for entry in form if entry), 0) > 0


def forms():
    for prefix in product(DIGITS, repeat=6):
        for k in range(-3, 4):
            form = (*prefix, k)
            if normalized(form):
                yield form


def valid_form(form):
    return (len(form) == 7 and all(type(entry) is int for entry in form)
            and all(entry in DIGITS for entry in form[:6])
            and abs(form[6]) <= 3 and normalized(form))


def inequality(form, sign):
    """The 9-coordinate row for the sign branch sign * (a·x + k*x8) >= T."""
    row = (*form[:6], 0, form[6], 0)
    return [-sign * entry for entry in row], -THRESHOLD[abs(form[6])]


def audit_grouping():
    offsets = defaultdict(set)
    original = 0
    constant = 0
    for vector in product(DIGITS, repeat=9):
        if not normalized(vector):
            continue
        original += 1
        form = (*vector[:6], sum(vector[6:]))
        offset = vector[8] - vector[6]
        if not any(form):
            assert abs(offset) >= 1
            constant += 1
            continue
        if not normalized(form):
            form = tuple(-entry for entry in form)
            offset = -offset
        offsets[form].add(offset)
    assert offsets.keys() == set(forms())
    for form, values in offsets.items():
        radius = THRESHOLD[abs(form[6])]
        # Consecutive offsets have overlapping open unit neighborhoods.
        # Their union is the full open interval (-radius, radius).
        assert values == set(range(1 - radius, radius))
    assert (original, constant, len(offsets)) == (9841, 3, 2551)
    return original, constant, len(offsets)


if __name__ == "__main__":
    original, constant, folded = audit_grouping()
    print(f"Exact grouping verified {original} original forms, {constant} automatic, {folded} folded.")
