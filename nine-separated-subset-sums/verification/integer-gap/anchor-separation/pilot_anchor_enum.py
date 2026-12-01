import json,sys,itertools,time
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
s=json.load(open(sys.argv[1]))
c=s['columns']; n=len(c); idx={k:i for i,k in enumerate(c)}
A=np.array([[float(Fr(a)) for a in r] for r,b,l in s['rows']]); b=np.array([float(Fr(b)) for r,b,l in s['rows']])
anchors=['prefix_61','prefix_64','prefix_40','prefix_43','prefix_41','prefix_44','prefix_59','prefix_62']
pats=list(itertools.product((-1,1),repeat=6))
def feas(eqs):
    if eqs:
        Ae=np.zeros((len(eqs),n)); be=np.zeros(len(eqs))
        for r,(k,e) in enumerate(eqs):
            Ae[r,idx[k]]=1
            for i in range(6): Ae[r,i]-=e[i]
    else: Ae=be=None
    r=linprog(np.zeros(n),A_ub=A,b_ub=b,A_eq=Ae,b_eq=be,bounds=[(None,None)]*n,method='highs')
    return r.status==0
t0=time.time(); nodes=0
sols=[]
def dfs(d,eqs,used):
    global nodes
    if d==len(anchors):
        sols.append(list(eqs)); return
    for e in pats:
        if e in used or tuple(-x for x in e) in used: continue
        nodes+=1
        eqs.append((anchors[d],e))
        if feas(eqs): dfs(d+1,eqs,used|{e})
        eqs.pop()
dfs(0,[],{tuple([-1]*6)})
print('nodes',nodes,'solutions',len(sols),'time',round(time.time()-t0,1))
for so in sols[:50]: print([ ''.join('+' if x>0 else '-' for x in e) for k,e in so])
json.dump([[[k,list(e)] for k,e in so] for so in sols],open(sys.argv[2],'w'))
