"""Affine forms in h, d, r with integer coefficients, rendering as Lean Nat expressions."""
from fractions import Fraction as Fr
class A:
    __slots__=('h','d','r','c')
    def __init__(s,h=0,d=0,r=0,c=0): s.h,s.d,s.r,s.c=h,d,r,c
    def __add__(s,o): o=A.of(o); return A(s.h+o.h,s.d+o.d,s.r+o.r,s.c+o.c)
    __radd__=__add__
    def __sub__(s,o): o=A.of(o); return A(s.h-o.h,s.d-o.d,s.r-o.r,s.c-o.c)
    def __rsub__(s,o): return A.of(o)-s
    def __mul__(s,k): return A(s.h*k,s.d*k,s.r*k,s.c*k)
    __rmul__=__mul__
    def __neg__(s): return s*(-1)
    @staticmethod
    def of(x): return x if isinstance(x,A) else A(c=x)
    def __repr__(s): return f"A(h={s.h},d={s.d},r={s.r},c={s.c})"
    def ev(s,h,d,r): return s.h*h+s.d*d+s.r*r+s.c
def term(coef,var):
    if coef==1: return var
    return f"{coef}*{var}"
def natexpr(pos_terms):
    return " + ".join(pos_terms) if pos_terms else "0"
def render_nonneg_parts(a,vars=('h','d','r')):
    """split affine a (no r) into positive and negative Lean sums"""
    pos=[];neg=[]
    for k,v in (('d',a.d),('h',a.h),('r',a.r)):
        if v>0: pos.append(term(v,k))
        elif v<0: neg.append(term(-v,k))
    if a.c>0: pos.append(str(a.c))
    elif a.c<0: neg.append(str(-a.c))
    return natexpr(pos), natexpr(neg)
def lean_ceil_div(L,a):
    """Nat expression >= 0 that equals ceil(L/a) when L>0 and is 0 when L<=0 (a>0). L has no r."""
    p,n=render_nonneg_parts(L + (a-1))
    if n=="0": return f"(({p}) / {a})"
    return f"(({p} - ({n})) / {a})"
def lean_floor_div(U,a):
    """Nat expression: floor(U/a) when U>=0, 0 when U<0."""
    p,n=render_nonneg_parts(U)
    if n=="0": return f"(({p}) / {a})"
    return f"(({p} - ({n})) / {a})"
