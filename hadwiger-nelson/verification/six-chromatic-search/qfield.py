"""Exact arithmetic in multiquadratic fields Q(sqrt p : p in PRIMES).

An element is a dict {squarefree positive int r: Fraction c} meaning sum c*sqrt(r).
Because square roots of distinct squarefree integers are linearly independent
over Q, this representation is canonical once zero coefficients are dropped,
so x == y is exact field equality.
"""
from fractions import Fraction as Q
import re

PRIMES = (2, 3, 5, 7, 11, 13)


def sqfree_split(n):
    """n = s^2 * r with r squarefree; return (s, r)."""
    assert n > 0
    s, r, p = 1, 1, 2
    m = n
    while p * p <= m:
        while m % (p * p) == 0:
            m //= p * p
            s *= p
        if m % p == 0:
            m //= p
            r *= p
        p += 1
    return s, r * m


def rmul(a, b):
    """sqrt(a)*sqrt(b) = c*sqrt(g)."""
    s, g = sqfree_split(a * b)
    return s, g


_RM = {}


def add(x, y):
    z = dict(x)
    for k, v in y.items():
        w = z.get(k, 0) + v
        if w:
            z[k] = w
        else:
            z.pop(k, None)
    return z


def neg(x):
    return {k: -v for k, v in x.items()}


def sub(x, y):
    return add(x, neg(y))


def mul(x, y):
    z = {}
    for a, u in x.items():
        for b, v in y.items():
            kk = (a, b)
            r = _RM.get(kk)
            if r is None:
                r = _RM[kk] = rmul(a, b)
            c, g = r
            z[g] = z.get(g, 0) + u * v * c
    return {k: v for k, v in z.items() if v}


def const(q):
    q = Q(q)
    return {1: q} if q else {}


def sqrt_rat(q):
    """sqrt of a positive rational q, exactly."""
    q = Q(q)
    assert q > 0
    # sqrt(n/d) = sqrt(n*d)/d
    s, r = sqfree_split(q.numerator * q.denominator)
    return {r: Q(s, q.denominator)}


def sigma(x, p):
    """Galois automorphism sqrt(p) -> -sqrt(p)."""
    return {k: (-v if k % p == 0 else v) for k, v in x.items()}


def inv(x):
    assert x, "division by zero"
    num = const(1)
    y = x
    for p in PRIMES:
        if any(k % p == 0 for k in y):
            c = sigma(y, p)
            num = mul(num, c)
            y = mul(y, c)
    assert list(y) == [1], y
    return {k: v / y[1] for k, v in num.items()}


def div(x, y):
    return mul(x, inv(y))


def is_one(x):
    return x == {1: Q(1)}


def to_float(x):
    import math
    return sum(float(v) * math.sqrt(k) for k, v in x.items())


def canon(x):
    return tuple(sorted(x.items()))


# ---- Mathematica-style expression parser (Sqrt[..], + - * /, parentheses)
_TOK = re.compile(r"\s*(?:(\d+)|(Sqrt\[)|([-+*/()\]]))")


def parse(s):
    toks = []
    pos = 0
    s = s.strip()
    while pos < len(s):
        m = _TOK.match(s, pos)
        if not m or m.end() == pos:
            raise ValueError("bad token at %r" % s[pos:])
        pos = m.end()
        if m.group(1):
            toks.append(("n", int(m.group(1))))
        elif m.group(2):
            toks.append(("sqrt", None))
        else:
            toks.append((m.group(3), None))
    toks.append(("end", None))
    i = [0]

    def peek():
        return toks[i[0]][0]

    def take(t=None):
        tk = toks[i[0]]
        if t is not None and tk[0] != t:
            raise ValueError("expected %s got %s in %r" % (t, tk, s))
        i[0] += 1
        return tk

    def expr():
        v = term()
        while peek() in "+-" and peek() != "end":
            op = take()[0]
            w = term()
            v = add(v, w) if op == "+" else sub(v, w)
        return v

    def term():
        v = unary()
        while peek() in ("*", "/"):
            op = take()[0]
            w = unary()
            v = mul(v, w) if op == "*" else div(v, w)
        return v

    def unary():
        if peek() == "-":
            take()
            return neg(unary())
        if peek() == "+":
            take()
            return unary()
        return atom()

    def atom():
        t = peek()
        if t == "n":
            return const(take()[1])
        if t == "(":
            take()
            v = expr()
            take(")")
            return v
        if t == "sqrt":
            take()
            v = expr()
            take("]")
            assert list(v) in ([1],), "Sqrt of irrational %r" % s
            return sqrt_rat(v[1])
        raise ValueError("unexpected %s in %r" % (t, s))

    v = expr()
    take("end")
    return v


def parse_point(line):
    line = line.strip()
    assert line[0] == "{" and line[-1] == "}"
    body = line[1:-1]
    # split at the top-level comma
    depth = 0
    for j, ch in enumerate(body):
        if ch in "([":
            depth += 1
        elif ch in ")]":
            depth -= 1
        elif ch == "," and depth == 0:
            return parse(body[:j]), parse(body[j + 1:])
    raise ValueError(line)


def fmt(x):
    """Canonical text: 'c1*r1 + ...' with radicand keys sorted."""
    if not x:
        return "0"
    return " + ".join("%s*s%d" % (v, k) for k, v in sorted(x.items()))
