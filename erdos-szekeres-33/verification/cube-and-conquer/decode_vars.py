"""Name DIMACS variables of the anchored target: decode_vars.py UPSTREAM id [id ...]

UPSTREAM is the hash-checked Baek-Balko checkout from fetch_upstream.sh. The
generator is rerun (k=7, cap 7, cup 6, 32 labels) and each variable is named by
the key under which etv_signotope created it: v(i,j,k) is the orientation of
zero-based residual labels i<j<k; cap/cup(i,j,d) say a d-cap/d-cup ends with
the pair i,j; cap/cup(i,j,k,d) are the corresponding triple-ended chain bits.
"""
import sys

sys.path.insert(0, sys.argv[1])
from lib.erdos import etv_signotope  # noqa: E402

e = etv_signotope(7, 7, 6, 32)
names = {}
for kind, table in (("v", e.v), ("cap", e.cap), ("cup", e.cup)):
    for key, x in table.items():
        c = x._cnf
        if len(c) == 1 and len(c[0]) == 1:
            lit = c[0][0]
            names.setdefault(abs(lit), ("-" if lit < 0 else "") + kind + str(key))
for a in sys.argv[2:]:
    i = int(a)
    print(i, names.get(abs(i)))
