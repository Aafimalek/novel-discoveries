#!/usr/bin/env python3
"""Independent exact-integer replay of the numeric inequalities."""
def C(n): return n*(n-1)//2
def H(n): return 1+n+C(n)
def atoms(x,l):
    a=0
    while a<=x and 1+x+C(a)<l: a+=1
    return max(0,6-x+a) if a<=x else 0
count=0
best=None
for k in range(9,54):
  for D in range(2,min(10,2*((k-1)//2))+1):
    for t in range(1,k*D//6+1):
      b=C(k)-2*t+k+8
      L=b+D
      W=L-3*k-5
      m=k+3-((3*(D-2)+3)//4)
      v=max(3,(6*t+D-1)//D)
      G=max(0,C(v-2)-3*t+2*D-1)
      P=atoms(k+4,b)
      R=atoms(k+2,b+2)
      margin=L+W*P+G*max(0,R-P)-H(m)
      assert margin>0,(k,D,t,margin)
      count+=1
      best=min(margin,best) if best is not None else margin
assert (count,best)==(12375,8)
print(f'Exact numeric cases: {count}; minimum margin: {best}.')
