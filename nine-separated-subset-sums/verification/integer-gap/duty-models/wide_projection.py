"""Exact substitution and positive Farkas lift for x9 = x8 + 1."""
from close_projection import lift_eliminated
from wide_fold import PAIR_NORMAL


def project_row(row):
    a, b = row
    return (*a[:7], a[7] + a[8]), b - a[8]


def expand(point):
    return (*point, point[7] + 1)


class WideProjection:
    dimension = 8
    project_row = staticmethod(project_row)
    expand = staticmethod(expand)

    def __init__(self, rows):
        indices = {(tuple(a), b): i for i, (a, b) in enumerate(rows)}
        try:
            self.corrections = ((8, indices[PAIR_NORMAL, 1],
                                 indices[tuple(-a for a in PAIR_NORMAL), -1]),)
        except KeyError as error:
            raise ValueError("missing signed wide-pair equality") from error

    def lift(self, rows, multipliers):
        return lift_eliminated(rows, multipliers, project_row, self.corrections)
