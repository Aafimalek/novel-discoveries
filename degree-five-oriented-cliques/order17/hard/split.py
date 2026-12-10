"""Partition by a selected two-path for each same-side anchor pair."""
from cases import cases
from cube import cubes
from surplus import model
from tight import A, AND, OR, pb, pairs

def weighted_one_out_input(s):
    # (a, index, b) = (1, 16, 1): r(anchor)=0, global excess=3,
    # and the required sum of repeat weights is 6. Every nonanchor
    # vertex has delta=+/-1 except vertex 1, which has delta=+3.
    # Adding 2 to each repeat's weight and halving gives total 6.
    facts=[]
    W=[]
    for u,v in pairs:
        if u==0:continue
        R=[A(u,v),A(v,u)]+[AND([A(x,k),A(k,y)]) for x,y in [(u,v),(v,u)] for k in range(17) if k not in (u,v)]
        for k in (2,3,4):
            z=f'extra_{u}_{v}_{k}'
            facts.append(f'(define-fun {z} () Bool {pb("ge",k,R)})')
            W.extend([z,z] if u==1 else [AND([f'o{u}_3',z])])
            W.append(AND([f'o{v}_3',z]))
    facts.append(f'(assert {pb("eq",6,W)})')
    return s.replace('(check-sat)','\n'.join(facts)+'\n(check-sat)')

def split_input(a,i,b,j):
    # Skip the potentially huge PB count of all duplicate routes here:
    # local surplus and pair caps remain. Dropping constraints is safe
    # for UNSAT; any SAT result still has to be a genuine graph witness.
    text=model(a,i,b,1,False)
    c=list(cases(a))[i]
    checked_cubes=cubes(a,c)
    pins=checked_cubes[j]
    # The cube chooses a representative under permutations within
    # equal-mask columns, so do not also require degree sorting there.
    text='\n'.join(l for l in text.splitlines() if not l.startswith('(assert (=>'))
    text=text.replace('(check-sat)','\n'.join(f'(assert {A(u,v)})' for u,v in pins)+'\n(check-sat)')
    if (a,i,b)==(1,16,1): text=weighted_one_out_input(text)
    return text

if __name__=='__main__':
    from pathlib import Path
    for l in Path(__file__).with_name('unresolved.txt').read_text().splitlines():
        a,i,b=map(int,l.split())
        for j in range(len(cubes(a,list(cases(a))[i]))): print(a,i,b,j)
