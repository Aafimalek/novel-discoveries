"""Generate band certificates: for h >= H0 and u0*h <= d <= u1*h, d % k != 0,
prove rowsBound even h d + 1 < d."""
import sys
from fractions import Fraction as Fr
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from famgen import *
from writefam import rstr, spike_rho, nu, LMAX
from writespk import G_of
from spiketest import groups

H0 = 60

# ---------- affine forms over (h,d,r) with rational coefficients ----------
class L:
    def __init__(s, h=0, d=0, r=0, c=0):
        s.h, s.d, s.r, s.c = Fr(h), Fr(d), Fr(r), Fr(c)
    def __add__(s, o):
        o = L.of(o); return L(s.h+o.h, s.d+o.d, s.r+o.r, s.c+o.c)
    __radd__ = __add__
    def __sub__(s, o):
        o = L.of(o); return L(s.h-o.h, s.d-o.d, s.r-o.r, s.c-o.c)
    def __rsub__(s, o): return L.of(o) - s
    def __mul__(s, k): k = Fr(k); return L(s.h*k, s.d*k, s.r*k, s.c*k)
    __rmul__ = __mul__
    def __truediv__(s, k): return s * (Fr(1)/Fr(k))
    @staticmethod
    def of(x):
        if isinstance(x, L): return x
        if isinstance(x, A): return L(x.h, x.d, x.r, x.c)
        return L(c=x)
    def __repr__(s): return f"L(h={s.h},d={s.d},r={s.r},c={s.c})"

def sc(u):
    """corner (s, cd): d = s h + cd; a band corner u means d = u h, a line ('L', s, cd)"""
    if isinstance(u, tuple): return Fr(u[1]), Fr(u[2])
    return Fr(u), Fr(0)

def at(f, u, rsel, eta):
    """value of f at the corner u, r=rsel ('lo' -> given, or 'R') as affine in h: returns (alpha, beta)"""
    s, cd = sc(u)
    alpha = f.h + f.d*s; beta = f.c + f.d*cd
    if rsel == 'R':
        alpha += f.r; beta += f.r*(eta-1)
    else:
        beta += f.r*rsel
    return alpha, beta

def max_over_h(alpha, beta):
    """sup over h >= H0 of alpha h + beta; None if unbounded"""
    if alpha > 0: return None
    return alpha*H0 + beta

def holds(f, u0, u1, eta, rlo=None, strict=True):
    """f(h,d,r) < 0 (or <= 0) for all h>=H0, d in [u0h,u1h], r in [rlo, R]"""
    rsels = [rlo, 'R'] if (rlo is not None and f.r != 0) else [rlo if rlo is not None else 1]
    for u in (u0, u1):
        for rs in rsels:
            a, b = at(f, u, rs, eta)
            m = max_over_h(a, b)
            if m is None: return False
            if strict and m >= 0: return False
            if not strict and m > 0: return False
    return True

def band_max_norm(lam, u0, u1):
    """max of lam(h,d)/h over band, h >= H0 (lam has no r)"""
    vals = []
    for u in (u0, u1):
        s, cd = sc(u)
        for p in (Fr(0), Fr(1, H0)):
            vals.append(lam.h + lam.d*s + (lam.c + lam.d*cd)*p)
    return max(vals)

def band_min(lam, u0, u1):
    """min over band of lam (absolute), as sign check: returns True if lam >= 0 on band"""
    for u in (u0, u1):
        s, cd = sc(u)
        a, b = lam.h + lam.d*s, lam.c + lam.d*cd
        # affine in h for h >= H0: need a >= 0 and a*H0 + b >= 0
        if a < 0 or a*H0 + b < 0: return False
    return True

def band_lt1(lam, u0, u1):
    """lam < 1 on band"""
    return holds(lam - 1, u0, u1, 0, None, strict=True)

# ---------- Lean rendering of a linear bound  X * den <= lin ----------
def lean_lin_bound(xexpr, lam):
    """returns Lean prop string: xexpr * den + neg <= pos, for lam = (a_h h + a_d d + a_c)"""
    from math import lcm
    den = lcm(lam.h.denominator, lam.d.denominator, lam.c.denominator)
    ah, ad, ac = lam.h*den, lam.d*den, lam.c*den
    pos = []; neg = []
    for coef, var in ((ad, 'd'), (ah, 'h')):
        coef = int(coef)
        if coef > 0: pos.append(f"{coef}*{var}")
        elif coef < 0: neg.append(f"{-coef}*{var}")
    ac = int(ac)
    if ac > 0: pos.append(str(ac))
    elif ac < 0: neg.append(str(-ac))
    P = " + ".join(pos) if pos else "0"
    lhs = f"{xexpr} * {den}" + (" + " + " + ".join(neg) if neg else "")
    return f"{lhs} ≤ {P}"

CLUSTER_MEMBERS = {'d0': [(0, 0), (1, 1), (2, 2), (3, 3)], 'dp': [(0, 1), (2, 3)], 'dm': [(1, 0), (3, 2)]}

def spike_cluster(v, w):
    return 'd0' if v == w else 'dp' if (v, w) in ((0, 1), (2, 3)) else 'dm'

def render_lin(lhs, lam, D):
    """lhs * D + neg <= pos for the linear bound lam"""
    ah, ad, ac = lam.h*D, lam.d*D, lam.c*D
    assert ah.denominator == 1 and ad.denominator == 1 and ac.denominator == 1
    pos = []; neg = []
    for coef, var in ((int(ad), 'd'), (int(ah), 'h')):
        if coef > 0: pos.append(f"{coef}*{var}")
        elif coef < 0: neg.append(f"{-coef}*{var}")
    ac = int(ac)
    if ac > 0: pos.append(str(ac))
    elif ac < 0: neg.append(str(-ac))
    P = " + ".join(pos) if pos else "0"
    return f"{lhs} * {D} + " + ("(" + " + ".join(neg) + ")" if neg else "0") + f" ≤ {P}"

def render_fact(x, ch, D):
    """x * D + neg <= pos for the chosen bound, with the band-wide denominator D"""
    if ch[0] == 'zero': return f"{x} * {D} + 0 ≤ 0"
    lam = ch[1] if ch[0] == 'lin' else L(h=Fr(ch[1]))
    if ch[0] == 'Mh' and Fr(ch[1]) <= 0: return f"{x} * {D} + 0 ≤ 0"
    ah, ad, ac = lam.h*D, lam.d*D, lam.c*D
    assert ah.denominator == 1 and ad.denominator == 1 and ac.denominator == 1
    pos = []; neg = []
    for coef, var in ((int(ad), 'd'), (int(ah), 'h')):
        if coef > 0: pos.append(f"{coef}*{var}")
        elif coef < 0: neg.append(f"{-coef}*{var}")
    ac = int(ac)
    if ac > 0: pos.append(str(ac))
    elif ac < 0: neg.append(str(-ac))
    P = " + ".join(pos) if pos else "0"
    lhs = f"{x} * {D} + " + ("(" + " + ".join(neg) + ")" if neg else "0")
    return f"{lhs} ≤ {P}"

def Mh_bound(xexpr, M):
    M = Fr(M)
    if M <= 0: return f"{xexpr} ≤ 0", L()
    return f"{xexpr} * {M.denominator} ≤ {M.numerator}*h", L(h=M)

# ---------- family data ----------
def fam_candidates(lows, ups, eta, u0=None, u1=None):
    """tagged candidate bounds hi+1-lo with lo from {1}∪lows, hi from {R}∪ups;
    tag ('z', j): pure condition ups[j] fails on the whole band (family empty);
    tag ('c', i, j): i = -1 for lo = 1, j = -1 for hi = R"""
    R = L(h=1, c=eta-1)
    for j, (U, a) in enumerate(ups):
        if a == 0 and u0 is not None and holds(L.of(U), u0, u1, eta, None, strict=True):
            return [(L(c=0), ('z', j))]
    lowc = [(-1, L(c=1))] + [(i, L.of(Lx)/a) for i, (Lx, a) in enumerate(lows)]
    upc = [(-1, R)] + [(j, L.of(U)/a) for j, (U, a) in enumerate(ups) if a != 0]
    return [(u - l + 1, ('c', i, j)) for (j, u) in upc for (i, l) in lowc]

def choose(cands, u0, u1):
    """pick bound: ('zero',None,0,tag) | ('lin',lam,mx,tag) | ('Mh',M,M,tag) minimizing band max"""
    best = None
    for lam, tag in cands:
        if tag[0] == 'z' or band_lt1(lam, u0, u1):
            return ('zero', None, Fr(0), tag)
        mx = band_max_norm(lam, u0, u1)
        if band_min(lam, u0, u1):
            cand = ('lin', lam, mx, tag)
        else:
            cand = ('Mh', max(Fr(0), mx), max(Fr(0), mx), tag)
        if best is None or cand[2] < best[2]: best = cand
    return best

def var_name(kind, X, v, w, l, tag):
    base = f"f{kind}{X}_{v}_{w}_{l}"
    if tag[0] == 'z': return f"{base}_z{tag[1]}"
    return f"{base}_c{tag[1]+1}_{tag[2]+1}"

def spike_lams(eta, v, w, l):
    """linear relaxations of the spike bound G: (rho+nu-l) and (R+nu-l), plus rho-range"""
    kind, F = within(eta, v, w, l)
    fr = F.r; F0 = L(F.h, F.d, 0, F.c)
    if fr > 0: rho = (L(c=0) - F0) / fr
    elif fr < 0: rho = F0 / (-fr)
    else: return None
    n = nu(eta, w)
    R = L(h=1, c=eta-1)
    return rho, rho + n - l, R + n - l

def spike_choice(eta, mem, u0, u1):
    """bound for the sum over members (all bounded by their G); returns list of candidates"""
    lam_sum = L(); R = L(h=1, c=eta-1)
    zero = True
    tot_lin = L(); tot_R = L()
    for (v, w, l) in mem:
        sl = spike_lams(eta, v, w, l)
        if sl is None: continue
        rho, lin, rcap = sl
        # inactive if rho > R+1 on band or rho+nu-l < 1 ... check rho - R - 1 > 0 on band
        if holds(R + 1 - rho, u0, u1, eta, None, strict=False):  # rho >= R+1: floor(rho) > R
            continue
        if holds(rho - 1, u0, u1, eta, None, strict=True):      # rho < 1: no row
            continue
        if band_lt1(lin, u0, u1):
            continue
        zero = False
        tot_lin = tot_lin + lin; tot_R = tot_R + rcap
    if zero: return ('zero', None, Fr(0))
    cands = [tot_lin, tot_R]
    best = None
    for lam in cands:
        mx = band_max_norm(lam, u0, u1)
        cand = ('lin', lam, mx) if band_min(lam, u0, u1) else ('Mh', max(Fr(0), mx), max(Fr(0), mx))
        if best is None or cand[2] < best[2]: best = cand
    return best

def combine_max(cA, cB, u0, u1):
    if cA[0] == 'zero': return cB
    if cB[0] == 'zero': return cA
    if cA[0] == 'lin' and cB[0] == 'lin':
        if band_min(cA[1] - cB[1], u0, u1): return cA
        if band_min(cB[1] - cA[1], u0, u1): return cB
    M = max(cA[2], cB[2])
    return ('Mh', M, M)

def group_of(eta, v, w, l):
    """(name, lgroup) of the exclusive spike group containing (v,w,l), or None"""
    for lg in range(0, LMAX+1):
        for name, Am, Bm in groups(eta, lg):
            if (v, w, l) in Am + Bm:
                if not Bm or lg == 0 or (name == 'dm' and lg == 1): return None
                if any(m[2] > LMAX or m[2] < 0 for m in Am+Bm): return None
                return (name, lg, Am, Bm)
    return None

def windows(eta, u0, u1):
    if eta == 0:
        Wup = lambda M: L(d=1, h=3, r=2, c=3) - L(h=4*M, r=2*M, c=3*M) + 1
        Wlo = lambda L0: L(h=3, r=1, c=2) + L(h=4*L0, r=2*L0, c=4*L0) - L(d=1)
        Aup = lambda M: L(d=1, h=3, r=1, c=2) - L(h=4*M, r=2*M, c=M) + 1
        Alo = lambda L0: L(h=4*L0, r=2*L0, c=4*L0) + L(h=4, r=2, c=2) - L(d=1)
    else:
        Wup = lambda M: L(d=1, h=3, r=3, c=3) - L(h=4*M, r=2*M, c=4*M) + 1
        Wlo = lambda L0: L(h=3, r=2, c=3) + L(h=4*L0, r=2*L0, c=5*L0) - L(d=1)
        Aup = lambda M: L(d=1, h=4, r=3, c=4) - L(h=4*M, r=2*M, c=2*M) + 1
        Alo = lambda L0: L(h=4*L0, r=2*L0, c=5*L0) + L(h=3, r=3, c=3) - L(d=1)
    def pick(up, lo, rlo):
        M = 1
        while not holds(up(M), u0, u1, eta, rlo, strict=False): M += 1
        L0 = 0
        while L0 + 1 < M and holds(lo(L0+1), u0, u1, eta, rlo, strict=False): L0 += 1
        return L0, M - L0
    return pick(Wup, Wlo, 1), pick(Aup, Alo, 2)

def lin_str(lam):
    return f"{lam}"

def band(eta, u0, u1, name, bstar=None):
    B, S, N, (Bn, Sn, Nn, Len, X) = phases(eta)
    (L0W, mW), (L0A, mA) = windows(eta, u0, u1)
    if L0W + mW - 1 > LMAX or L0A + mA - 1 > LMAX:
        raise ValueError(f"window beyond LMAX for band {u0},{u1}")
    k = L(h=2, c=1+eta)
    # far
    Afar = 0
    while not holds(L(d=1) - L(h=4*Afar, c=4*Afar) + (L(h=1) if eta else 0) + 1, u0, u1, eta, None, strict=False):
        Afar += 1
    if eta == 0:
        while not holds(L(d=1) - L(h=4*Afar, c=4*Afar) + 1, u0, u1, eta, None, strict=False): Afar += 1
        farv = 2*Afar*Afar + 3*Afar
    else:
        while not holds(L(d=1, h=1) - L(h=4*Afar, c=5*Afar) + 1, u0, u1, eta, None, strict=False): Afar += 1
        farv = 2*Afar*Afar + 2*Afar
    # Phi bounds: d/k <= c1, (d-k)/(k+1) <= c2
    c1 = 0
    while not holds(L(d=1) - (c1+1)*k + 1, u0, u1, eta, None, strict=False): c1 += 1
    c2 = 0
    while not holds(L(d=1) - k - (c2+1)*(k+1) + 1, u0, u1, eta, None, strict=False): c2 += 1   # (d-k)/(k+1) <= c2
    extras = 4 + farv + 2*c1 + 4*c2 + 4 + 6     # bnd with max 6 (B*-term) = 6 off the lines
    if bstar == 'all':          # max 6 B* <= k - 3 (h >= 5)
        extras = L(c=extras - 6) + k - 3
    elif bstar is not None:     # line d = j k: B* = k - 3 - j >= 6
        extras = L(c=extras - 6) + k - 3 - bstar
    facts = []      # (lean have stmt, proof)
    variants = set()
    total = L.of(extras)
    seen_groups = set()
    for v in range(4):
        for w in range(4):
            for l in range(L0W, L0W+mW):
                kind, data = within(eta, v, w, l)
                x = f"FW{X} h d {v} {w} {l}"
                if kind in ('down', 'up'):
                    lows, ups = bounds_from(data)
                    ch = choose(fam_candidates(lows, ups, eta, u0, u1), u0, u1)
                    stmt = ('S', x, ch)
                    lam = L() if ch[0] == 'zero' else ch[1] if ch[0] == 'lin' else L(h=ch[1])
                    tag = ch[3]; variants.add(('W', v, w, l, tag))
                    vn = var_name('W', X, v, w, l, tag)
                    facts.append((stmt, f"have t := {vn} h d" + (" (by omega)" if tag[0] == 'z' else "") + "; omega",
                                  ('W', v, w), lam))
                    total = total + lam
                else:
                    g = group_of(eta, v, w, l)
                    if g is not None:
                        gname, lg, Am, Bm = g
                        if (gname, lg) in seen_groups: continue
                        seen_groups.add((gname, lg))
                        cA = spike_choice(eta, Am, u0, u1); cB = spike_choice(eta, Bm, u0, u1)
                        ch = combine_max(cA, cB, u0, u1)
                        xs = " + ".join(f"FW{X} h d {a} {b} {c}" for (a, b, c) in Am+Bm)
                        x = f"({xs})"
                        proof = f"have t := gW{X}_{gname}_{lg} h d; repeat' (split at t); all_goals omega"
                    else:
                        ch = spike_choice(eta, [(v, w, l)], u0, u1)
                        rho = spike_rho(eta, v, w, l)
                        proof = (f"have t := sW{X}_{v}_{w}_{l} h d" + (" (by omega)" if rho is None else "") +
                                 "; repeat' (split at t); all_goals omega")
                    stmt = ('S', x, ch)
                    lam = L() if ch[0] == 'zero' else ch[1] if ch[0] == 'lin' else L(h=ch[1])
                    facts.append((stmt, proof, ('S', spike_cluster(v, w)), lam))
                    total = total + lam
    for v in range(4):
        for w in range(4):
            for s in range(L0A, L0A+mA):
                kap, cons = adj_constraints(eta, v, w, s)
                lows, ups = bounds_from(cons)
                ch = choose(fam_candidates(lows, ups, eta, u0, u1), u0, u1)
                x = f"FA{X} h d {v} {w} {s}"
                stmt = ('S', x, ch)
                lam = L() if ch[0] == 'zero' else ch[1] if ch[0] == 'lin' else L(h=ch[1])
                tag = ch[3]; variants.add(('A', v, w, s, tag))
                vn = var_name('A', X, v, w, s, tag)
                facts.append((stmt, f"have t := {vn} h d" + (" (by omega)" if tag[0] == 'z' else "") + "; omega",
                              ('A', v, w), lam))
                total = total + lam
    # one common denominator for every fact keeps omega's eliminations from growing;
    # when the exact one is large, round every bound up onto the grid 1/D0 (h, d >= 0)
    from math import lcm, ceil
    def den_of(ch):
        if ch[0] == 'lin': return lcm(ch[1].h.denominator, ch[1].d.denominator, ch[1].c.denominator)
        if ch[0] == 'Mh': return Fr(ch[1]).denominator
        return 1
    D = 1
    for (st, *_) in facts: D = lcm(D, den_of(st[2]))
    if D > 10**5:
        up = lambda q, D0: Fr(ceil(q*D0), D0)
        for D0 in (27720, 360360, 12252240):
            new = []
            tot = L(c=0) + (total - sum((f[3] for f in facts), L()))
            for (st, pf, key, lam) in facts:
                ch = st[2]
                if ch[0] == 'lin':
                    l2 = L(h=up(ch[1].h, D0), d=up(ch[1].d, D0), c=up(ch[1].c, D0))
                    ch2 = ('lin', l2) + tuple(ch[2:]); lam2 = l2
                elif ch[0] == 'Mh':
                    M2 = up(Fr(ch[1]), D0); ch2 = ('Mh', M2, M2) + tuple(ch[3:]); lam2 = L(h=M2)
                else:
                    ch2 = ch; lam2 = lam
                new.append((('S', st[1], ch2), pf, key, lam2)); tot = tot + lam2
            if holds(tot + 1 - L(d=1), u0, u1, eta, None, strict=True):
                facts, total, D = new, tot, D0
                break
        else:
            raise ValueError(f"no rounding grid closes band {u0},{u1}")
    ok = holds(total + 1 - L(d=1), u0, u1, eta, None, strict=True)
    # facts are summed per cluster (one phase pair, or one spike group type) first
    clusters = {}
    for i, (st, pf, key, lam) in enumerate(facts):
        if key not in clusters: clusters[key] = ([], L())
        idx, tot = clusters[key]
        clusters[key] = (idx + [i], tot + lam)
    cl = [(key, CLUSTER_MEMBERS[key[1]] if key[0] == 'S' else [(key[1], key[2])], idx, tot)
          for key, (idx, tot) in clusters.items()]
    facts = [(render_fact(st[1], st[2], D), pf) for (st, pf, key, lam) in facts]
    return ok, dict(bstar=bstar, L0W=L0W, mW=mW, L0A=L0A, mA=mA, Afar=Afar, c1=c1, c2=c2, facts=facts, total=total,
                    variants=variants, clusters=cl, D=D)

if __name__ == '__main__':
    eta = int(sys.argv[1]); u0 = Fr(sys.argv[2]); u1 = Fr(sys.argv[3])
    ok, info = band(eta, u0, u1, 'test')
    print('ok', ok, {k: v for k, v in info.items() if k not in ('facts',)})
    print(len(info['facts']), 'facts')

def frac_hyp(u, side):
    """Lean hypothesis for d >= u h (side 'lo') or d <= u h (side 'hi')"""
    u = Fr(u)
    if side == 'lo': return f"{u.numerator} * h ≤ {u.denominator} * d"
    return f"{u.denominator} * d ≤ {u.numerator} * h"

def emit_band(eta, u0, u1, name, info):
    """Band (u0 <= d/h <= u1) or line (u0 = ('L', 2j, j(1+eta))): rowsPairBound + bnd + 1 < d."""
    B, S, N, (Bn, Sn, Nn, Len, X) = phases(eta)
    ev = 'true' if eta else 'false'
    K = f"2*h+1+{eta}" if eta else "2*h+1"
    L0W, mW, L0A, mA = info['L0W'], info['mW'], info['L0A'], info['mA']
    A, c1, c2, bstar = info['Afar'], info['c1'], info['c2'], info['bstar']
    wlo = "Or.inl rfl" if L0W == 0 else "Or.inr (by omega)"
    alo = "Or.inl rfl" if L0A == 0 else "Or.inr (by omega)"
    famthm = 'rowsPair_le_famO' if eta == 0 else 'rowsPair_le_famE'
    farthm = 'farBoundO' if eta == 0 else 'farBoundE'
    NL = chr(10)
    if isinstance(u0, tuple):
        j = bstar
        reg = f"(hl : d = {j} * ({K}))"
        reguse = "hl"
    else:
        reg = f"(lo : {frac_hyp(u0,'lo')}) (hi : {frac_hyp(u1,'hi')})"
        reguse = "lo hi"
    hyps = f"(h d : Nat) (hh : {H0} ≤ h) {reg} (hd : 0 < d)"
    pre = []
    for kk, (stmt, proof) in enumerate(info['facts']):
        steps = [s.strip() for s in proof.split(';')]
        if not any(s.startswith('repeat') for s in steps):
            steps = steps[:-1] + ["repeat' (split at t)", "all_goals omega"]
        pre.append(f"theorem {name}_f{kk} {hyps} :{NL}    {stmt} := by{NL}" + NL.join("  " + s for s in steps) + NL)
    # one theorem per cluster: its window sums are bounded by the sum of its facts.
    # omega is slow when atoms carry the coefficient D next to h and d, so the
    # facts are added as terms, regrouped by an AC identity (same linear form,
    # which omega closes at once), and the atom sum is generalized to one variable.
    import re
    D = info['D']
    def lhs_atoms(stmt):
        return re.findall(r'F[WA][OE] h d [0-9]+ [0-9]+ [0-9]+', stmt.split(' ≤ ')[0])
    def tree(names):
        if len(names) == 1: return names[0]
        mid = len(names) // 2
        return f"Nat.add_le_add ({tree(names[:mid])}) ({tree(names[mid:])})"
    def lhs_atoms(stmt):
        return re.findall(r'F[WA][OE] h d [0-9]+ [0-9]+ [0-9]+', stmt.split(' ≤ ')[0])
    def addtree(names):
        if len(names) == 1: return names[0]
        mid = len(names) // 2
        return f"addFacts {D} ({addtree(names[:mid])}) ({addtree(names[mid:])})"
    def xtree(xs):
        if len(xs) == 1: return xs[0]
        mid = len(xs) // 2
        return f"({xtree(xs[:mid])} + {xtree(xs[mid:])})"
    def fact_x(stmt):
        return stmt.split(f" * {D} + ")[0]
    def fact_np(stmt):
        rest = stmt.split(f" * {D} + ", 1)[1]
        n, p = rest.split(" ≤ ")
        return n, p
    for ci, (key, members, idx, tot) in enumerate(info['clusters']):
        if key[0] == 'A':
            terms = [f"lsum (fun σ => FA{X} h d {v} {w} σ) {L0A} {mA}" for (v, w) in members]
            inw = [f"FA{X} h d {v} {w} {l}" for (v, w) in members for l in range(L0A, L0A + mA)]
        else:
            terms = [f"lsum (fun ℓ => FW{X} h d {v} {w} ℓ) {L0W} {mW}" for (v, w) in members]
            inw = [f"FW{X} h d {v} {w} {l}" for (v, w) in members for l in range(L0W, L0W + mW)]
        allat = []
        for kk in idx:
            for a2 in lhs_atoms(info['facts'][kk][0]):
                if a2 not in allat: allat.append(a2)
        LHS = "(" + " + ".join(terms) + ")"
        # the statement is the sum of the facts exactly as addFacts builds it, so the
        # proof ends with `exact` (omega can loop on near-identical sums with large literals)
        NT = xtree(["(" + fact_np(info['facts'][kk][0])[0] + ")" for kk in idx])
        PT = xtree(["(" + fact_np(info['facts'][kk][0])[1] + ")" for kk in idx])
        stmt = f"{LHS} * {D} + {NT} ≤ {PT}"
        # a two-member group fact at the window edge has one member outside the
        # window; drop it (it is nonnegative) so the sum matches the window exactly
        body = []; xs = []
        for kk in idx:
            ats = lhs_atoms(info['facts'][kk][0])
            out = [a2 for a2 in ats if a2 not in inw]
            if not out:
                body.append(f"  have b{kk} := {name}_f{kk} h d hh {reguse} hd")
                xs.append(fact_x(info['facts'][kk][0]))
            else:
                assert len(ats) == 2 and len(out) == 1, (name, kk, ats)
                keep = ats[0] if out[0] == ats[1] else ats[1]
                lem = "dropR" if out[0] == ats[1] else "dropL"
                body.append(f"  have b{kk} := {lem} {D} ({name}_f{kk} h d hh {reguse} hd)")
                xs.append(keep)
        TX = xtree(xs)
        body += [f"  have S := {addtree([f'b{kk}' for kk in idx])}",
                 "  clear " + " ".join(f"b{kk}" for kk in idx),
                 f"  have u : {LHS} = {TX} := by",
                 "    simp only [lsum, Nat.reduceAdd, Nat.add_zero]; omega",
                 f"  generalize {TX} = Y at S u",
                 f"  generalize {LHS} = Z at u ⊢",
                 "  subst u",
                 "  exact S"]
        pre.append(f"theorem {name}_c{ci} {hyps} :{NL}    {stmt} := by{NL}" + NL.join(body) + NL)
    head = f"theorem {name} (h d : Nat) (hh : {H0} ≤ h) {reg}"
    if bstar is None:
        head += f"{NL}    (nl : d % ({K}) ≠ 0)"
    lines = [head + f" :{NL}    rowsPairBound {ev} h d + bnd {ev} h d + 1 < d := by",
             "  have hd : 0 < d := by omega",
             f"  unfold bnd",
             "  simp only [cutoff, Bool.false_eq_true, ite_true, ite_false, Nat.add_zero]"]
    if bstar is None:
        lines.append(f"  rw [if_neg nl]")
        lines.append(f"  have q1 : d / ({K}) ≤ {c1} := div_le_of _ _ _ (by omega) (by omega)")
    elif bstar == 'all':
        lines.append(f"  have q1 : d / ({K}) ≤ {c1} := div_le_of _ _ _ (by omega) (by omega)")
        lines.append(f"  have hB : (if d % ({K}) = 0 then ({K} - 3) - d / ({K}) else 0) ≤ {K} - 3 := by{NL}    generalize d / ({K}) = q; split <;> omega")
    else:
        lines.append(f"  have q0 : d / ({K}) = {bstar} := by subst hl; exact Nat.mul_div_cancel _ (by omega)")
        lines.append(f"  have m0 : d % ({K}) = 0 := by subst hl; exact Nat.mul_mod_left _ _")
        lines.append(f"  rw [if_pos m0, q0]")

    lines += [f"  have q2 : (d - ({K})) / ({K} + 1) ≤ {c2} := div_le_of _ _ _ (by omega) (by omega)",
              f"  have hp := {famthm} h d {L0W} {mW} {L0A} {mA} {A} hd",
              f"    (fun r h1 h2 => ⟨by omega, {wlo}⟩) (fun r h1 h2 => ⟨by omega, {alo}⟩)",
              f"    ({farthm} h d {A} (by omega))",
              "  simp only [psum, List.range_succ, List.range_zero, List.nil_append, List.map_append,",
              "    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero] at hp",
              f"  unfold {'farO' if eta == 0 else 'farE'} at hp"]
    nf = len(info['clusters'])
    for kk in range(nf):
        lines.append(f"  have b{kk} := {name}_c{kk} h d hh {reguse} hd")
    leaves = []
    for (key, members, idx, tot) in info['clusters']:
        terms = [f"lsum (fun σ => FA{X} h d {v} {w} σ) {L0A} {mA}" if key[0] == 'A'
                 else f"lsum (fun ℓ => FW{X} h d {v} {w} ℓ) {L0W} {mW}" for (v, w) in members]
        leaves.append("(" + " + ".join(terms) + ")")
    TX = xtree(leaves)
    farv = 2*A*A + 3*A if eta == 0 else 2*A*A + 2*A
    lines += [f"  have S := {addtree([f'b{kk}' for kk in range(nf)])}",
              "  clear " + " ".join(f"b{kk}" for kk in range(nf)),
              f"  have hpT : rowsPairBound {ev} h d ≤ 4 + {TX} + {farv} := by omega",
              "  clear hp",
              f"  generalize {TX} = Y at S hpT"]
    if bstar is None:
        lines.append(f"  generalize d / ({K}) = Q1 at q1 ⊢")
    if bstar == 'all':
        lines.append(f"  generalize d / ({K}) = Q1 at q1 hB ⊢")
    if bstar == 'all':
        lines.append(f"  generalize (if d % ({K}) = 0 then ({K} - 3) - Q1 else 0) = BB at hB ⊢")
    lines += [f"  generalize (d - ({K})) / ({K} + 1) = Q2 at q2 ⊢",
              f"  generalize rowsPairBound {ev} h d = RP at hpT ⊢",
              "  omega", ""]
    return NL.join(pre) + NL + NL.join(lines)

def write_bands(eta, bands, path, modname, imports):
    X = 'O' if eta == 0 else 'E'
    body = []
    for idx, (u0, u1, info) in enumerate(bands):
        body.append(emit_band(eta, u0, u1, f"band{X}_{modname}_{idx}", info))
    hdr = f"""import {imports}

/-! Generated by `gen/writeband.py`: band certificates ({'odd' if eta==0 else 'even'} rows, h ≥ 60). -/

namespace Golomb.AW
open Golomb

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

private theorem addFacts {{a b c a' b' c' : Nat}} (D : Nat) (h1 : a * D + b ≤ c) (h2 : a' * D + b' ≤ c') :
    (a + a') * D + (b + b') ≤ c + c' := by
  rw [Nat.add_mul]; omega

private theorem dropR {{a b n p : Nat}} (D : Nat) (h : (a + b) * D + n ≤ p) : a * D + n ≤ p := by
  rw [Nat.add_mul] at h; omega

private theorem dropL {{a b n p : Nat}} (D : Nat) (h : (a + b) * D + n ≤ p) : b * D + n ≤ p := by
  rw [Nat.add_mul] at h; omega

"""
    open(path, 'w', encoding='utf-8', newline='\n').write(hdr + "\n".join(body) + "\nend Golomb.AW\n")
