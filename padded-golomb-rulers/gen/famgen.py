"""Generate band-independent family lemmas (Lean) for one parity."""
import sys
from affine import A, lean_ceil_div, lean_floor_div
def phases(eta):
    if eta==0:
        B=[A(h=1,c=1),A(h=2,r=1,c=2),A(h=3,r=1,c=2),A()]
        S=[A(h=4,r=2,c=4),A(h=4,r=2,c=4),A(h=4,r=2,c=3),A(h=4,r=2,c=3)]
        N=[A(r=1),A(r=1),A(r=1),A(r=1,c=1)]
        P=('oB','oS','oN','oddLen','O')
    else:
        B=[A(),A(h=1,r=1,c=1),A(h=2,r=1,c=2),A(h=3,r=2,c=3)]
        S=[A(h=4,r=2,c=5),A(h=4,r=2,c=5),A(h=4,r=2,c=4),A(h=4,r=2,c=4)]
        N=[A(r=1),A(r=1),A(r=1),A(r=1,c=-1)]
        P=('eB','eS','eN','evenLen','E')
    return B,S,N,P
def shiftr(a,k):   # a(r) -> a(r+k)
    return A(a.h,a.d,a.r,a.c+a.r*k)
def bounds_from(constraints):
    """constraints: list of F meaning F>=0; returns lows [(L,a)], ups [(U,a)] for r,
    and pure conditions (F0 with no r) appended to ups as (F0, 0)."""
    lows=[];ups=[]
    for F in constraints:
        fr=F.r; F0=A(F.h,F.d,0,F.c)
        if fr>0: lows.append((-F0,fr))      # fr r >= -F0
        elif fr<0: ups.append((F0,-fr))     # -fr r <= F0
        else: ups.append((F0,0))            # pure condition F0 >= 0
    return lows,ups
def lohi(lows,ups,R):
    from affine import render_nonneg_parts
    lo="1"
    for L,a in lows: lo=f"(max {lo} {lean_ceil_div(L,a)})"
    hi=R
    conds=[]
    for U,a in ups:
        if a==0:
            p,n=render_nonneg_parts(U)
            conds.append(f"{n} ≤ {p}")
        else:
            hi=f"(min {hi} {lean_floor_div(U,a)})"
    for c in conds:
        hi=f"(if {c} then {hi} else 0)"
    return lo,hi
def within(eta,v,w,l):
    B,S,N,P=phases(eta)
    sv,sw=S[v],S[w]
    dS=sv.c-sw.c
    D=A(d=1)
    if dS==1:   # down
        X=B[w]+l*S[w]-B[v]
        cons=[X-D, -(X-D-N[v]+1), -(X-D+l-N[w]+1)]
        return 'down',cons
    if dS==-1:  # up
        Y=B[v]+D-B[w]-l*S[w]
        cons=[Y, -(Y-N[v]+1), -(Y+l-N[w]+1)]
        return 'up',cons
    # equal: B_v + d = B_w + l*S_v  -> F = B_w + l S_v - B_v - d = 0
    F=B[w]+l*S[v]-B[v]-D
    return 'eq',F

def adjZ(eta,v,w,sig):
    """Z(r) = kappa*j as affine in (h,d,r) for adjacency family; returns (kappa, Z, Nv, Nw_prev)"""
    B,S,N,P=phases(eta)
    cv=S[v].c; cw=S[w].c
    kap=cv-cw+2
    Bw_prev=shiftr(B[w],-1); Nw_prev=shiftr(N[w],-1)
    Sv=S[v]
    D=A(d=1)
    if eta==0:
        # d + kap j + Bv(r) = h+1 + (4-cv) r + sig*Sv(r) + Bw(r-1)
        Z=A(h=1,c=1)+A(r=4-cv)+sig*Sv+Bw_prev-B[v]-D
    else:
        # d + kap j + Bv(r) + (h+1+r) = r(5-cv) + sig*Sv(r) + Bw(r-1)
        Z=A(r=5-cv)+sig*Sv+Bw_prev-B[v]-A(h=1,r=1,c=1)-D
    return kap,Z,N[v],Nw_prev
def adj_constraints(eta,v,w,sig):
    kap,Z,Nv,Nwp=adjZ(eta,v,w,sig)
    cons=[Z, kap*Nwp - kap - Z, Z - kap*sig + A(r=kap), kap*(Nv - 1 + sig) - A(r=kap) - Z]
    return kap,cons
