"""Derive only the resolution/weakening nodes needed for a replayed RUP proof."""
from pathlib import Path
import sys
from itertools import count
import json

def read_dimacs(path):
    C = {}
    for line in Path(path).read_text().splitlines():
        if not line or line[0] in 'cp':continue
        row=list(map(int,line.split()))
        assert row[-1]==0 and 0 not in row[:-1]
        C[len(C)+1]=frozenset(row[:-1])
    return C

def read_proof(path):
    for line in Path(path).read_text().splitlines():
        row=line.split()
        if not row or row[0]=='c' or row[1]=='d':continue
        ints=list(map(int,row))
        i=ints.index(0)
        assert ints[-1]==0 and all(j>0 for j in ints[i+1:-1]), 'only RUP supported'
        yield ints[0],frozenset(ints[1:i]),ints[i+1:-1]

def resolution(raw,proof):
    ref={i:i for i in raw}
    clauses=dict(raw)
    ops={i:('input',i) for i in raw}
    ix=count(len(raw)+1)
    def add(C,op):
        j=next(ix)
        clauses[j]=C;ops[j]=op
        return j
    for id,C,hints in proof:
        assert id not in ref and not any(-l in C for l in C)
        assumed={-l for l in C}
        deriv=[]
        conflict=None
        for h in hints:
            q=ref[h]
            old=clauses[q]
            assert not (old & assumed), (id,h,'satisfied reason')
            remain={l for l in old if -l not in assumed}
            if not remain:
                conflict=q
                break
            assert len(remain)==1,(id,h,len(remain))
            l,=remain
            assumed.add(l);deriv.append((l,q))
        assert conflict is not None,(id,'no conflict')
        cur=conflict
        for p,q in reversed(deriv):
            D=clauses[cur]
            if -p not in D:continue
            assert p in clauses[q]
            left,right=(q,cur) if p>0 else (cur,q)
            cur=add((D-{-p})|(clauses[q]-{p}),('resolve',left,right,abs(p)))
        assert clauses[cur]<=C
        ref[id]=cur if clauses[cur]==C else add(C,('weaken',cur))
        if not C:
            dest=ref[id]
            live=set()
            todo=[dest]
            while todo:
                k=todo.pop()
                if k in live:continue
                live.add(k)
                step=ops[k]
                if step[0]=='resolve':todo.extend(step[1:3])
                if step[0]=='weaken':todo.append(step[1])
            return dest,{k:clauses[k] for k in sorted(live)},{k:ops[k] for k in sorted(live)}
    raise ValueError('no empty clause')

if __name__=='__main__':
    dst,C,ops=resolution(read_dimacs(sys.argv[1]),read_proof(sys.argv[2]))
    print(json.dumps({'root':dst,'clauses':{j:sorted(c) for j,c in C.items()},'ops':ops},sort_keys=True))
