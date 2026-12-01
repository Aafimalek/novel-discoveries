"""Float pilot: separation branch-and-bound over one anchor assignment."""
import json,sys,itertools,time
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
s=json.load(open(sys.argv[1])); sols=json.load(open(sys.argv[2]))
lim=int(sys.argv[3]) if len(sys.argv)>3 else 200000
c=s['columns']; n=len(c); idx={k:i for i,k in enumerate(c)}
A0=np.array([[float(Fr(a)) for a in r] for r,b,l in s['rows']]); b0=np.array([float(Fr(b)) for r,b,l in s['rows']])
# all nonzero {-1,0,1}^9 vectors up to sign (first nonzero positive)
C=[v for v in itertools.product((-1,0,1),repeat=9) if any(v) and next(x for x in v if x)>0]
C=np.array(C,float)  # 9841 x 9
def run(sol):
    Ae=np.zeros((len(sol),n)); be=np.zeros(len(sol))
    for r,(k,e) in enumerate(sol):
        Ae[r,idx[k]]=1
        for i in range(6): Ae[r,i]-=e[i]
    nodes=0; leaves=0; found=None
    stack=[[]]
    while stack:
        br=stack.pop(); nodes+=1
        if nodes>lim: return nodes,leaves,'LIMIT'
        A=A0; b=b0
        if br:
            Ab=np.zeros((len(br),n)); bb=np.zeros(len(br))
            for r,(ci,sg) in enumerate(br):   # sg*c.x >= 1  ->  -sg*c.x <= -1
                Ab[r,:9]=-sg*C[ci]; bb[r]=-1
            A=np.vstack([A0,Ab]); b=np.concatenate([b0,bb])
        r=linprog(np.zeros(n),A_ub=A,b_ub=b,A_eq=Ae,b_eq=be,bounds=[(None,None)]*n,method='highs')
        if r.status!=0: leaves+=1; continue
        x=r.x[:9]; v=np.abs(C@x)
        done={ci for ci,_ in br}
        cand=np.argsort(v)
        ci=next((int(k) for k in cand if v[k]<1-1e-9 and int(k) not in done),None)
        if ci is None:
            return nodes,leaves,('POINT',list(r.x))
        stack.append(br+[(ci,-1)]); stack.append(br+[(ci,1)])
    return nodes,leaves,'INFEASIBLE'
t0=time.time()
for k,sol in enumerate(sols):
    res=run(sol)
    print(k,[''.join('+' if x>0 else '-' for x in e) for _,e in sol],res[0],res[1],res[2] if isinstance(res[2],str) else res[2][0],round(time.time()-t0,1),flush=True)
    if not isinstance(res[2],str): print(res[2])
