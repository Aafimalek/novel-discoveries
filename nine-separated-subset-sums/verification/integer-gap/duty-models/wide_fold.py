"""Exact grouped separation rows when the normalized top pair differs by one."""
from itertools import product

from close_fold import DIGITS, normalized


# Forbidden open interval for form @ (x1, ..., x8), indexed by c8+c9.
FORBIDDEN = {-2: (0, 2), -1: (-1, 2), 0: (-2, 2), 1: (-2, 1), 2: (-2, 0)}
PAIR_NORMAL = (0,) * 7 + (-1, 1)
PAIR_EQUALITY = {(PAIR_NORMAL, 1), (tuple(-a for a in PAIR_NORMAL), -1)}


def supported(model):
    return (model["branch"] in {"low45", "high6"} and
            PAIR_EQUALITY <= {(tuple(row), rhs) for row, rhs in model["rows"]})


def forms():
    for prefix in product(DIGITS, repeat=7):
        for k in FORBIDDEN:
            form = (*prefix, k)
            if normalized(form):
                yield form


def valid_form(form):
    return (len(form) == 8 and all(type(a) is int for a in form)
            and all(a in DIGITS for a in form[:7])
            and form[7] in FORBIDDEN and normalized(form))


def inequality(form, sign):
    """Return the 9-coordinate row for the requested side of the interval."""
    lo, hi = FORBIDDEN[form[7]]
    if sign == 1:
        return [-a for a in form] + [0], -hi
    if sign == -1:
        return [*form, 0], lo
    raise ValueError("invalid wide fold sign")
