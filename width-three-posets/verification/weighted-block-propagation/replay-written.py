#!/usr/bin/env python3
"""Independent replay of the written block condition for WrittenBlockExample.lean.

Offset-eight double-layer branch of ordinal-block-credit.md with tail length 9,
labels as in the Lean file (0 = a isolated, 1 = b, 2 = q, layers {3,4},{5,6},
x_k = 7+k, y_k = 16+k). For every rail cut (I, J) whose heads are incomparable
it recomputes H, i, j, A, B and checks A*B <= s*(A+B) with the written slack
s = H-1+max(min(i,j),|i-j|) if i+j > 0, and s = Gamma-H-1 for some pair of
labels dominating the preceding prefix if i = j = 0. Untrusted cross-check of
the kernel-checked `written_table`; it uses only the definitions, not Lean.
"""
def lvl(z): return 0 if z<=1 else 1 if z==2 else 2 if z<=4 else 3 if z<=6 else 4
def onX(z): return z<16
def ti(z): return z-7 if z<16 else z-16
def lt(u,v):
    if u==0 or v==0: return False
    if lvl(u)<lvl(v): return True
    if lvl(u)==4 and lvl(v)==4:
        return ti(u)<ti(v) if onX(u)==onX(v) else ti(u)+8<=ti(v)
    return False
le=lambda u,v: u==v or lt(u,v)
V=range(25)
assert all(not(le(u,v) and le(v,w)) or le(u,w) for u in V for v in V for w in V)
br=[z for z in V if z!=0]
X=[1,2,3,5]+list(range(7,16)); Y=[4,6]+list(range(16,25))
low=lambda u: [z for z in br if le(z,u)]
cnt=0; worst=None
for I in range(13):
  for J in range(11):
    x,y=X[I],Y[J]
    if le(x,y) or le(y,x): continue
    D=set(X[:I])|set(Y[:J])
    ideal=all(z in D for w in D for z in br if le(z,w))
    k=lvl(x); assert lvl(y)==k
    pre=[z for z in br if lvl(z)<k]; H=len(pre)
    i=len([z for z in X[:I] if lvl(z)==k]); j=len([z for z in Y[:J] if lvl(z)==k])
    A=len([z for z in Y[J:] if not lt(x,z)]); B=len([z for z in X[I:] if not lt(y,z)])
    if i+j>0:
        s=H-1+max(min(i,j),abs(i-j)); ok=A*B<=s*(A+B)
    else:
        ok=False
        for q1 in pre:
          for q2 in pre:
            if all(le(z,q1) or le(z,q2) for z in pre):
              d1,d2=len(low(q1)),len(low(q2)); G=max(H+min(d1,d2),2*max(d1,d2)); s=max(G-H-1,0)
              if A*B<=s*(A+B): ok=True
    cnt+=1
    tag = "ideal" if ideal else "non-ideal"
    print(f"cut I={I} J={J} {tag} H={H} i={i} j={j} A={A} B={B} ok={ok}")
    assert ok
print(f"all {cnt} incomparable rail cuts satisfy the written condition")
