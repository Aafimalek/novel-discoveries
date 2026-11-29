#!/usr/bin/env python3
"""Exact bidirectional numeric clause address and streaming cross-check."""
from bisect import bisect_right
from collections import Counter
from hashlib import sha256
from itertools import combinations,accumulate,chain
from math import comb
import json
from pathlib import Path
from prior_stream import Side,sign_id,cross,packet

def prefix(xs):
    return list(accumulate(xs,initial=0))

class RowIndex:
    def __init__(self,n,k,A,B):
        assert n>=3 and k>=2 and A>=2 and B>=2
        self.n=n;self.k=k;self.limit=[A,B]
        self.P=list(combinations(range(n),2))
        self.T=list(combinations(range(n),3))
        self.Q=list(combinations(range(n),4))
        self.pidx={t:i for i,t in enumerate(self.P)}
        self.tidx={t:i for i,t in enumerate(self.T)}
        self.qidx={t:i for i,t in enumerate(self.Q)}
        self.Poff=[];self.Toff=[]
        self.D={('sign',*t):i+1 for i,t in enumerate(self.T)}
        starts=[0]
        for s,L in enumerate(self.limit):
            self.Poff.append(prefix(min(L,v-u+1)-1+int(L<=v-u+1) for u,v in self.P))
            self.Toff.append(prefix(self.triple_weight(s,t) for t in self.T))
            self.D.update({key:len(self.D)+i+1 for i,key in enumerate(chain(
                (('pair',s,d,u,v) for u,v in self.P for d in range(2,min(L,v-u+1)+1)),
                (('state',s,d,*t) for t in self.T for d in range(4,self.extent(s,t)+1))))})
            starts.append(starts[-1]+self.Poff[-1][-1]+self.Toff[-1][-1])
        self.Xoff=prefix(max(0,hi-lo+1) for lo,hi in map(self.cross_range,self.P))
        starts.append(starts[-1]+self.Xoff[-1])
        starts.append(starts[-1]+6*len(self.Q));self.start=starts
    def extent(self,s,t):
        a,b,c=t
        return min(self.limit[s],(b-a if s==0 else c-b)+2)
    def tails(self,s,t):
        return range(t[2]+1,self.n) if s==0 else range(t[0])
    def triple_weight(self,s,t):
        D=self.extent(s,t);L=self.limit[s]
        return max(0,D-2)+max(0,min(D,L-1)-2)*len(self.tails(s,t))
    def cross_range(self,t):
        a,c=t;w=c-a+1;A,B=self.limit
        return max(2,self.k+2-min(B,w)),min(self.k,A,w)
    def state(self,s,d,t):
        if d==3:return (2*s-1)*self.D['sign',*t]
        return self.D['state',s,d,*t]
    def locate(self,i):
        assert 0<=i<self.start[-1]
        s=bisect_right(self.start,i)-1;j=i-self.start[s]
        if s==3:
            q,slot=divmod(j,6)
            return ('packet',self.Q[q],slot)
        if s==2:
            pos=bisect_right(self.Xoff,j)-1;t=self.P[pos]
            lo,_=self.cross_range(t)
            return ('cross',t,lo+j-self.Xoff[pos])
        if j<self.Poff[s][-1]:
            pos=bisect_right(self.Poff[s],j)-1;t=self.P[pos]
            slot=j-self.Poff[s][pos]
            return ('pair',s,t,slot)
        j-=self.Poff[s][-1]
        pos=bisect_right(self.Toff[s],j)-1;t=self.T[pos]
        step=1+len(self.tails(s,t))
        d,slot=divmod(j-self.Toff[s][pos],step)
        return ('triple',s,t,3+d,slot)
    def address(self,key):
        if key[0]=='packet':
            _,t,slot=key
            return self.start[3]+6*self.qidx[t]+slot
        if key[0]=='cross':
            _,t,d=key
            return self.start[2]+self.Xoff[self.pidx[t]]+d-self.cross_range(t)[0]
        if key[0]=='pair':
            _,s,t,slot=key
            return self.start[s]+self.Poff[s][self.pidx[t]]+slot
        _,s,t,d,slot=key
        return self.start[s]+self.Poff[s][-1]+self.Toff[s][self.tidx[t]]+                (d-3)*(1+len(self.tails(s,t)))+slot
    def clause(self,key):
        if key[0]=='packet':
            _,(a,b,c,d),j=key
            p,q,r,s=(self.D['sign',*t] for t in ((a,b,c),(a,b,d),(a,c,d),(b,c,d)))
            return ((-p,-s,q),(-q,-s,r),(-p,-r,q),(p,s,-q),(q,s,-r),(p,r,-q))[j]
        if key[0]=='cross':
            _,t,d=key
            return (-self.D['pair',0,d,*t],-self.D['pair',1,self.k+2-d,*t])
        if key[0]=='pair':
            _,s,(a,c),j=key
            L=self.limit[s]; supported=int(L<=c-a+1)
            if j==0:return (self.D['pair',s,2,a,c],)
            if j==1 and supported:return (-self.D['pair',s,L,a,c],)
            d=j+2-supported
            return (-self.D['pair',s,d,a,c],self.D['pair',s,d-1,a,c])
        _,s,(a,b,c),d,j=key
        x=self.state(s,d,(a,b,c))
        if j==0:return (-x,self.D['pair',s,d,a,c])
        e=self.tails(s,(a,b,c))[j-1]
        assert d<self.limit[s]
        if s==0:return (-x,self.D['sign',b,c,e],self.state(s,d+1,(a,c,e)))
        return (-x,-self.D['sign',e,a,b],self.state(s,d+1,(e,a,c)))
    def body(self,i):
        return (' '.join(map(str,self.clause(self.locate(i))))+' 0\n').encode('ascii')
    def header(self):
        return f'p cnf {len(self.D)} {self.start[-1]}\n'.encode('ascii')

def audit(n,k,A,B,external=None):
    idx=RowIndex(n,k,A,B)
    cap=Side(n,A,False,comb(n,3));cup=Side(n,B,True,cap.base+cap.size)
    ref=chain(cap.rows(n),cup.rows(n),cross(n,k,cap,cup),packet(n))
    count=0;dig=sha256(idx.header())
    if external: assert external.readline()==idx.header()
    for i,values in enumerate(ref):
        q=idx.locate(i);assert idx.address(q)==i and idx.clause(q)==values,(i,q)
        rr=idx.body(i);dig.update(rr)
        if external:assert external.readline()==rr,(i,q)
        count=i+1
    assert count==idx.start[-1] and len(idx.D)==cup.base+cup.size
    if external:assert not external.read(1)
    return {'n':n,'k':k,'cap':A,'cup':B,'variables':len(idx.D),'rows':count,
            'offsets_zero_based':idx.start,'sha256':dig.hexdigest()}

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('--target-external',type=Path)
    a=p.parse_args()
    small=Counter()
    for n in range(3,12):
        for cap in range(2,7):
            for cup in range(2,7):
                for k in range(2,8):
                    r=audit(n,k,cap,cup)
                    small['instances']+=1;small['rows']+=r['rows']
    print(json.dumps(dict(small),sort_keys=True))
    if a.target_external:
        with a.target_external.open('rb') as f:r=audit(32,7,7,6,f)
    else:r=audit(32,7,7,6)
    print(json.dumps(r,sort_keys=True))
