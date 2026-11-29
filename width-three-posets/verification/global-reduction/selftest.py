"""Self-tests: brute-force extension counts, and the 77-cut example of
weighted-block-propagation/replay-cuts.py (all 100 proper ideals certified)."""
import itertools, random
from posets import generate, ups, canonical
from hypotheses import extension_counts, Branch, certificate

def brute(down):
    n = len(down)
    t = 0; N = [[0]*n for _ in range(n)]
    for perm in itertools.permutations(range(n)):
        pos = {v: i for i, v in enumerate(perm)}
        if all(pos[j] < pos[i] for i in range(n) for j in range(n) if down[i] >> j & 1):
            t += 1
            for a in range(n):
                for b in range(n):
                    if a != b and pos[a] < pos[b]: N[a][b] += 1
    return t, N

checked = 0
for n, ps in generate(6):
    for P in ps:
        assert extension_counts(P) == brute(P), P
        checked += 1
print("extension counts agree with brute force on", checked, "posets (n<=6)")

# independent width filter: all posets n<=7 (width 10) filtered by brute-force width
def width(P):
    n = len(P); up = ups(P); w = 1
    for k in range(2, n+1):
        if any(all(not ((P[x]|up[x]) >> y & 1) for x, y in itertools.combinations(c, 2))
               for c in itertools.combinations(range(n), k)): w = k
    return w
a = {n: len(ps) for n, ps in generate(7)}
b = {n: sum(1 for P in ps if width(P) <= 3) for n, ps in generate(7, width=10)}
assert a == b, (a, b)
print("width<=3 class counts agree with brute-force filter:", a)

# 77-cut example: isolated a=0, b=1, p=2, x_k=3+k, y_k=14+k
n = 25
lt = set()
X = [3+k for k in range(11)]; Y = [14+k for k in range(11)]
for rail in ([1, 2], X, Y):
    for i, u in enumerate(rail):
        for v in rail[i+1:]: lt.add((u, v))
for u in (1, 2):
    for v in X + Y: lt.add((u, v))
lt |= {(X[0], Y[2]), (X[1], Y[3]), (Y[2], X[2])}
ch = True
while ch:
    new = {(u, w) for (u, v) in lt for (v2, w) in lt if v == v2} - lt
    ch = bool(new); lt |= new
down = tuple(sum(1 << u for u in range(n) if (u, v) in lt) for v in range(n))
br = Branch(down, ups(down), 0, 1)
ids = [D for D in br.ideals() if D and D != br.mask]
kinds = [certificate(br, D) for D in ids]
assert len(ids) == 100 and all(kinds)
print("77-cut example:", len(ids), "proper ideals, all certified;",
      sum(k[0] == "weighted" for k in kinds), "need the weighted certificate")
