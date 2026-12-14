from tight import make, run, pb, OR, AND, A, pairs
from cases import cases
from weighted import possibilities, signatures, VALUES
from pathlib import Path
import sys, itertools as I

def model(a,i,b,t,repeat_bound=True):
    c=list(cases(a))[i]
    E,M,D=c
    ns=[0]*5+[m.bit_count()-1 for m in M]
    for u,v in E:
        if u<a:ns[v+1]+=1
        if v>=a:ns[u+1]+=1
    d,_,r,w,_,_,K=signatures(a,c)
    S=6-(a-2)**2-2*b
    cap=S-r
    assert cap>=0
    lines=[pb('eq',b-K,[f'b{i}' for i in range(5,17)])]
    prefix=[]
    for dr in ('o','i'):
        for u in range(17):
            arcs=[A(u,v) if dr=='o' else A(v,u) for v in range(17) if v!=u]
            for k in range(1,5):prefix.append(f'(define-fun {dr}{u}_{k} () Bool {pb("eq",k,arcs)})')
            for k in range(2,5):prefix.append(f'(define-fun ge{dr}{u}_{k} () Bool {pb("ge",k,arcs)})')
    poss=[co for b0,co in possibilities(a,c) if b0==b]
    lines.append(OR([AND([pb('eq',m,[f'o{u}_{k}' for u in range(5,17)]) for k,m in enumerate(co,1)]) for co in poss]))
    for u in range(1,17):
        P=[AND([A(u,v),f'geo{v}_{k}']) for v in range(17) if v!=u for k in range(2,5)]
        P += [AND([A(v,u),f'gei{v}_{k}']) for v in range(17) if v!=u for k in range(2,5)]
        lines.append(pb('ge',6+ns[u],P))
        lines.append(pb('le',6+ns[u]+cap,P))
    extra=[]
    for u,v in pairs:
        if u==0:continue
        rs=[A(u,v),A(v,u)]+[AND([A(x,k),A(k,y)]) for x,y in [(u,v),(v,u)] for k in range(17) if k not in (u,v)]
        lines.append(pb('le',1+cap,rs))
        if repeat_bound:
            for k in range(2,2+cap):extra.append(pb('ge',k,rs))
    if repeat_bound:lines.append(pb('eq',cap,extra))
    s=make(a,c,t)
    # The base file declares arcs before all constraints; put derived atoms at the end.
    patch='\n'.join(prefix+[f'(assert {line})' for line in lines])
    return s.replace('(check-sat)',patch+'\n(check-sat)')
if __name__=='__main__':
    a,i,b,t,rep=map(int,sys.argv[1:])
    s=model(a,i,b,t,bool(rep))
    v=run(s);st=v.splitlines()[0]
    assert st in ('sat','unsat','unknown'),v[:1000]
    print(a,i,b,st,flush=True)
    if st=='sat':
        Path(f'surplus-witness-{a}-{i}-{b}.log').write_text(v)
        Path(f'surplus-witness-{a}-{i}-{b}.smt2').write_text(s)
