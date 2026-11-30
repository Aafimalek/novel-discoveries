"""Exact substitution and Farkas lifting for the two close-triple equalities."""
from fractions import Fraction


def project_row(row):
    """Substitute (x7, x8, x9) = (X - 1, X, X + 1) in one inequality."""
    a, b = row
    return (*a[:6], sum(a[6:])), b + a[6] - a[8]


def expand(point):
    x = point[6]
    return (*point[:6], x - 1, x, x + 1)


class CloseProjection:
    def __init__(self, rows):
        indices = {(tuple(a), b): i for i, (a, b) in enumerate(rows)}
        self.equality_indices = []
        for tail, rhs in (((1, -1, 0), -1), ((0, -1, 1), 1)):
            a = (0,) * 6 + tail
            try:
                self.equality_indices.append((
                    indices[a, rhs], indices[tuple(-v for v in a), -rhs],
                ))
            except KeyError as error:
                raise ValueError("missing signed close-triple equality") from error

    def lift(self, rows, multipliers):
        """Lift a positive projected support with at most two original rows."""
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
        if any(residual[:6]) or sum(residual[6:]) or rhs + residual[6] - residual[8] >= 0:
            raise ValueError("support is not a projected Farkas contradiction")
        for axis, (positive, negative) in zip((6, 8), self.equality_indices, strict=True):
            correction = -residual[axis]
            if correction:
                i = positive if correction > 0 else negative
                lifted[i] = lifted.get(i, Fraction(0)) + abs(correction)
        return lifted
