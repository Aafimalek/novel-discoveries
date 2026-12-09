"""Plan every band/line certificate for h >= 60 and 3h < d <= UTOP*h, both parities."""
import sys, json, math
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from fractions import Fraction as Fr
import writefam, writeband
writefam.LMAX = 70; writeband.LMAX = 70
from writeband import band
from bandplan import plan

UTOP = 252

def geo_plan(eta, u0=Fr(24), u1=Fr(UTOP), ratio=Fr(6, 5)):
    out = []; u = u0
    while u < u1:
        v = min(u1, Fr(math.ceil(u * ratio * 2), 2))
        ok, info = band(eta, u, v, 'x', bstar='all')
        while not ok:
            v = u + (v - u) / 2
            ok, info = band(eta, u, v, 'x', bstar='all')
        out.append((u, v, info)); u = v
    return out

def full_plan(eta):
    items = []
    for (a, b, info) in plan(eta):          # (3, 24]
        ok, inf2 = band(eta, a, b, 'x', bstar='all')
        if ok: items.append(('band', a, b, inf2))
        else:
            ok1, inf1 = band(eta, a, b, 'x')   # keeps nl
            assert ok1
            items.append(('band', a, b, inf1))
    items += [('band', a, b, info) for (a, b, info) in geo_plan(eta)]
    for j in ((2,) if eta == 0 else (2, 3)):
        c = ('L', 2*j, j*(1+eta))
        ok, info = band(eta, c, c, 'x', bstar=j)
        assert ok, (eta, j)
        items.append(('line', c, c, info))
    return items

if __name__ == '__main__':
    for eta in (0, 1):
        items = full_plan(eta)
        nl = [(float(a), float(b)) for (kind, a, b, i) in items if kind == 'band' and i['bstar'] is None]
        print('eta', eta, 'items', len(items), 'facts', sum(len(i['facts']) for *_, i in items),
              'variants', len(set().union(*[i['variants'] for *_, i in items])), 'nl bands', nl)
