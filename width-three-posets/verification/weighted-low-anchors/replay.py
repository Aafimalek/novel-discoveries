"""Exact interleaving and clipped-prefix replay for the separation example."""
from itertools import combinations
from fractions import Fraction

H, nx, ny, i, j = 2, 9, 10, 2, 3
U, C = H+i+j, H+i+j+1
du, dv = H+i, H+j
A, B = ny-j, nx-i
alpha, beta = U-du, U-dv
M = U - Fraction(alpha*beta, alpha+beta)
old = max(U+min(du,dv), 2*max(du,dv))
head = C + Fraction(A*B, A+B)
assert old == 11 < head == Fraction(23,2) < 2*M == Fraction(58,5)

ranks = set()
num = 0
for xs in combinations(range(1+H, 1+H+nx+ny), nx):
    ys = sorted(set(range(1+H, 1+H+nx+ny)) - set(xs))
    ranks.add((xs[i], ys[j], xs[i-1], ys[j-1]))
    num += 1
assert num == 92378
assert max(Fraction(B*x+A*y,A+B) for x,y,u,v in ranks) == head
assert min(Fraction(beta*u+alpha*v,alpha+beta) for x,y,u,v in ranks) == M
for x,y,u,v in ranks:
    for k in range(1,2+H+nx+ny):
        fx,fy,fu,fv = (min(z,k) for z in (x,y,u,v))
        assert (alpha+beta)*(B*fx+A*fy) <= 2*(A+B)*(beta*fu+alpha*fv)
print(f"{num} interleavings, {len(ranks)} position tuples; all clipped cutoffs pass.")
print(f"Equal/repeated-anchor credit: {old}; head envelope: {head}; weighted anchor credit: {2*M}.")
