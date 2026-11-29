#!/usr/bin/env python3
"""Exact 114-point control replay, no solver."""
import argparse,importlib.util,json
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations,product
from pathlib import Path

PINS={'native':'dbfa98684962ca65a1dd5302f002b60999b4b1d7d58a4e753c018f3559592a5f',
      'local':'7d25911e7740b8ce2ddf9846d3f11562611fb73f30b7b4825f388012a01a49ec',
      'residue':'a08579e99ecbb839d064b8c790950296524ee35df96569b50fb8b309608b432e'}
D=24599
FAC=tuple((-3)**bool(i&1)*33**bool(i&2)*(-D)**bool(i&4) for i in range(8))
def sha(p):return sha256(p.read_bytes()).hexdigest()
def mod(p,label):
    assert sha(p)==PINS[label],p
    spec=importlib.util.spec_from_file_location('attach_'+label,p)
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
    return m

def mul(a,b):
    o=[F(0)]*8
    for i,x in enumerate(a):
        if not x:continue
        for j,y in enumerate(b):
            if y:o[i^j]+=x*y*FAC[i&j]
    return tuple(o)
def norm(m,a):return mul(a,m.bar(a))
def independent(a):
    V=3*D
    def square(p):
        a,b,c,d=p
        return a*a+33*b*b+V*c*c+33*V*d*d,2*a*b+2*V*c*d,2*a*c+66*b*d,2*a*d+2*b*c
    R=(a[0],a[2],-a[5],-a[7])
    I=(a[1],a[3],a[4]/3,a[6]/3)
    return tuple(x+3*y for x,y in zip(square(R),square(I)))
def strrow(x):return [str(a) for a in x]

def native_patch(m):
    h=m.scale(m.add(m.ONE,m.s),F(1,2))
    w,c=m.ONE,{m.ZERO}
    for _ in range(6):c.add(w);w=m.mul(w,h)
    assert w==m.ONE and len(c)==7
    T={m.add(x,y) for x in c for y in c}
    assert len(T)==19
    sig=m.scale(m.add(m.q(15),m.mul(m.r,m.s)),F(1,18))
    mid=[m.scale(m.add(m.s,m.ONE),F(1,2)),m.scale(m.sub(m.s,m.ONE),F(1,2))]
    M=[m.ZERO,m.s,m.mul(sig,m.s),*mid,*(m.mul(sig,p) for p in mid)]
    P=T|set(M)
    assert len(M)==len(set(M))==7 and len(P)==22
    return P,M

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('native','local','residue','out'):p.add_argument(k,type=Path)
    z=p.parse_args()
    m=mod(z.native,'native');nf=mod(z.local,'local');pr=mod(z.residue,'residue')
    assert D==17*1447 and 1447%17!=0
    # Valid independence of the three rational square classes: -3,33,-D.
    s,r,j=m.s,m.r,m.j
    x1=m.add(m.q(F(1,2)),m.scale(mul(r,s),F(1,12)))
    x0=m.sub(x1,m.ONE)
    t=F(26,19)
    l=m.scale(m.add(m.q(13),m.scale(s,8)),F(1,19))
    cb=F(9779,14820)
    rho=m.scale(m.add(m.q(9779),m.scale(j,71)),F(1,14820))
    rho2=mul(rho,rho)
    y0,y1=m.scale(x0,t),m.scale(x1,t)
    C0,C1=m.add(y0,l),m.add(y0,m.bar(l))
    assert norm(m,x0)==norm(m,x1)==m.q(F(15,16))
    assert norm(m,rho)==norm(m,rho2)==norm(m,l)==m.ONE
    assert m.add(l,m.bar(l))==m.q(t) and F(15,16)*(1+t*t-2*t*cb)==1
    assert norm(m,m.sub(y1,y0))==m.q(t*t)
    for y in (y0,y1):
        assert all(norm(m,m.sub(y,c))==m.ONE for c in (C0,C1))
    P,M=native_patch(m)
    outer={m.add(y,p) for y in (y0,y1) for p in P}|{C0,C1}
    mid={m.add(x0,p) for p in P}
    assert len(outer)==46 and len(mid)==22
    Rs=(m.ONE,rho,rho2)
    G=[sorted({mul(Rs[i],q) for q in vs}) for i,vs in enumerate((outer,mid,outer))]
    V=sum(G,[])
    assert len(V)==len(set(V))==114
    cs=[]
    for i,q in enumerate(G):
        c=[pr.residue(nf,m.sub(mul(m.bar(Rs[i]),g),x0 if i==1 else y1)) for g in q]
        cs+=c if i==1 else [j^2 for j in c]
    assert Counter(cs)=={0:27,1:25,2:33,3:29}
    pos={v:i for i,v in enumerate(V)}
    tag=[k for k in range(3) for _ in G[k]]
    E=[]; inside=Counter()
    paircheck=0
    for i,j in combinations(range(len(V)),2):
        q=m.sub(V[i],V[j])
        N=norm(m,q)
        assert not any(N[h] for h in (1,3,4,6))
        zind=independent(q)
        assert (N[0],N[2],-N[5],-N[7])==zind
        paircheck+=1
        if N==m.ONE:
            E.append((i,j))
            assert cs[i]!=cs[j]
            if tag[i]==tag[j]:inside[tag[i]]+=1
    assert paircheck==6441 and len(E)==252 and inside=={0:100,1:48,2:100}
    intended={tuple(sorted((pos[mul(rho,x)],pos[mul(Rs[k],y)])))
              for x,y in ((x0,y0),(x1,y1)) for k in (0,2)}
    actual={e for e in E if tag[e[0]]!=tag[e[1]]}
    assert actual==intended and len(actual)==4
    es=set(E)
    mark=[pos[q] for q in [y0,y1,C0,C1,mul(rho,x0),mul(rho,x1),
                        *(mul(rho2,v) for v in (y0,y1,C0,C1))]]
    assert len(set(mark))==10
    assert len([e for e in es if set(e)<=set(mark)])==13
    cycles=[]
    for cand in combinations(sorted(mark),5):
        esub=[(i,j) for i,j in combinations(cand,2) if (i,j) in es]
        if len(esub)!=5:continue
        adj={x:{y for a,b in esub for u,y in ((a,b),(b,a)) if u==x} for x in cand}
        if any(len(v)!=2 for v in adj.values()):continue
        visit=[min(cand),min(adj[min(cand)])]
        while len(visit)<5:
            visit.append(next(iter(adj[visit[-1]]-{visit[-2]})))
        assert len(set(visit))==5 and visit[0] in adj[visit[-1]]
        cycles.append(visit)
    assert len(cycles)==4
    # One explicitly verified Moser spindle embedded in the middle.
    MOS=[pos[mul(rho,m.add(x0,q))] for q in M]
    me=[(i,j) for i,j in combinations(range(7),2)
        if tuple(sorted((MOS[i],MOS[j]))) in es]
    assert len(me)==11
    tries=0
    for rest in product(range(3),repeat=6):
        norm_palette=(0,*rest)
        assert any(norm_palette[i]==norm_palette[j] for i,j in me)
        tries+=1
    assert tries==729
    u=m.sub(mul(rho,x1),y1)
    relative=mul(u,m.bar(rho))
    assert norm(m,u)==norm(m,relative)==m.ONE
    assert relative[0]==F(1051,21660)==(1-t*cb)/2
    assert nf.vv(relative[0],5)==-1
    # Root image sqrt(D) -> 2 mod5 in the enlarged coefficient ring.
    assert 2*2%5==D%5
    z.out.mkdir(exist_ok=False)
    graph={'basis_squares':[-3,33,-D],'coordinates':list(map(strrow,V)),
        'unit_edges':E,'four_colors':cs,'copy_of_vertex':tag,
        'marked_site_ids':mark,'marked_induced_pentagons':cycles,
        'moser_ids':MOS,'moser_edges_local':me,'cross_edges':sorted(actual),
        'ratio_relative_to_middle_unit':strrow(relative)}
    (z.out/'exact-114.json').write_text(json.dumps(graph,separators=(',',':'))+'\n')
    report={'sites':114,'copy_sizes':[len(q) for q in G],'norm_pairs':paircheck,
          'unit_edges':len(E),'within_copy_edges':[inside[i] for i in range(3)],
          'cross_edges':sorted(actual),'four_color_sizes':[Counter(cs)[i] for i in range(4)],
          'marked_sites':len(mark),'marked_edges':13,'marked_induced_pentagons':cycles,
          'spindle_normalized_three_color_assignments_excluded':tries,
          'relative_direction_constant':str(relative[0]), 'its_v5':-1,
          'exact_graph_sha256':sha(z.out/'exact-114.json')}
    (z.out/'summary.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))

if __name__=='__main__':main()
