"""Exact substitution and Farkas lifting for the two close-triple equalities."""
from fractions import Fraction


def project_row(row):
    """Substitute (x7, x8, x9) = (X - 1, X, X + 1) in one inequality."""
    a, b = row
    return (*a[:6], sum(a[6:])), b + a[6] - a[8]


def expand(point):
    x = point[6]
    return (*point[:6], x - 1, x, x + 1)


def lift_eliminated(rows, multipliers, project, corrections):
    """Lift a positive projected support using the signed eliminated equalities."""
    lifted = {}
    residual = [Fraction(0)] * 9
    rhs = Fraction(0)
    for i, weight in multipliers.items():
        if not (0 <= i < len(rows)) or weight <= 0:
            raise ValueError("invalid projected support")
        a, b = rows[i]
        lifted[i] = weight
        for j, coefficient in enumerate(a):
            residual[j] += weight * coefficient
        rhs += weight * b
    projected, bound = project((residual, rhs))
    if any(projected) or bound >= 0:
        raise ValueError("support is not a projected Farkas contradiction")
    for axis, positive, negative in corrections:
        correction = -residual[axis]
        if correction:
            i = positive if correction > 0 else negative
            lifted[i] = lifted.get(i, Fraction(0)) + abs(correction)
    return lifted


class CloseProjection:
    dimension = 7
    project_row = staticmethod(project_row)
    expand = staticmethod(expand)

    def __init__(self, rows):
        indices = {(tuple(a), b): i for i, (a, b) in enumerate(rows)}
        self.corrections = []
        for axis, tail, rhs in ((6, (1, -1, 0), -1), (8, (0, -1, 1), 1)):
            a = (0,) * 6 + tail
            try:
                self.corrections.append((
                    axis, indices[a, rhs], indices[tuple(-v for v in a), -rhs],
                ))
            except KeyError as error:
                raise ValueError("missing signed close-triple equality") from error

    @property
    def equality_indices(self):
        return [(positive, negative) for _, positive, negative in self.corrections]

    def lift(self, rows, multipliers):
        return lift_eliminated(rows, multipliers, project_row, self.corrections)
