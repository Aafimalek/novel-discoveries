from cases import cases
import itertools as I
import ctypes as C
import sys
import json
from pathlib import Path
pairs=list(I.combinations(range(17),2))
A=lambda i,j: f'a{i}_{j}'
def N(x):return f'(not {x})'
def AND(xs):return '(and '+' '.join(xs)+')'
def OR(xs):return '(or '+' '.join(xs)+')'
def pb(op,b,xs):
    if not xs: return str((0==b if op=='eq' else 0<=b if op=='le' else 0>=b)).lower()
    return f'((_ pb{op} {b} '+('1 '*len(xs)).strip()+') '+' '.join(xs)+')'
def make(a,case,t,extra=0):
    E,M,D=case
    E=set(E)
    lines=[f'(set-option :timeout {t})', '(set-option :sat.random_seed 3)']
    for i,j in I.permutations(range(17),2):lines.append(f'(declare-const {A(i,j)} Bool)')
    def out(c):lines.append(f'(assert {c})')
    def pin(i,j,yes):out(A(i,j) if yes else N(A(i,j)))
    for i,j in pairs:
        out(N(AND([A(i,j),A(j,i)])))
        options=[A(i,j),A(j,i)]+[AND([A(x,k),A(k,y)]) for x,y in [(i,j),(j,i)] for k in range(17) if k not in (i,j)]
        out(OR(options))
    for i in range(17):
        iv=[A(j,i) for j in range(17) if j!=i]
        ov=[A(i,j) for j in range(17) if j!=i]
        if i==0:continue
        out(pb('eq',5,iv+ov))
        if i>=5:
            lines.append(f'(declare-const b{i} Bool)')
            out(pb('ge',1,ov));out(pb('le',4,ov))
            out(f'(= b{i} '+OR([pb('eq',1,ov),pb('eq',4,ov)])+')')
        else: out(pb('eq',D[i-1],ov if i<=a else iv))
    for i in range(1,17):
        pin(0,i,i<=a)
        pin(i,0,a<i<=4)
    out(pb('le',6//2-(a==1)-sum(d in (1,4) for d in D),[f'b{i}' for i in range(5,17)]))
    for i,j in I.permutations(range(4),2):pin(i+1,j+1,(i,j) in E)
    for j,m in enumerate(M,5):
        for i in range(1,5):
            u,v=(i,j) if i<=a else (j,i)
            pin(u,v,(m>>(i-1))&1)
        if j>5 and m==M[j-6]:
            r=[A(j-1,k) for k in range(17) if k!=j-1]
            s=[A(j,k) for k in range(17) if k!=j]
            for d in range(2,5):out(f'(=> {pb("ge",d,r)} {pb("ge",d,s)})')
    # Total desired paths incident to v is its degree plus the sum of
    # continuation semidegrees at its selected neighbors.
    for i in range(17):
        ov=[A(i,j) for j in range(17) if j!=i]
        for d in range(2,5):
            lines.append(f'(define-fun o{i}_{d} () Bool {pb("ge",d,ov)})')
        iv=[A(j,i) for j in range(17) if j!=i]
        for d in range(2,5):
            lines.append(f'(define-fun i{i}_{d} () Bool {pb("ge",d,iv)})')
    spent=sum(D)-12
    for v in range(1,17):
        productivity=[AND([A(v,j),f'o{j}_{d}']) for j in range(17) if j!=v for d in range(2,5)]
        productivity += [AND([A(j,v),f'i{j}_{d}']) for j in range(17) if j!=v for d in range(2,5)]
        # d(v)=5 and each continuation semidegree starts at one.
        out(pb('ge',6,productivity))
        tv=6-(a-2)**2-2*sum(d in (1,4) for d in D)
        for other in range((tv+1)//2+1):
            # If other or more unbalanced outside vertices, tighter budget.
            if 2*other>tv:break
            h=pb('ge',other,[f'b{i}' for i in range(5,17)])
            out(f'(=> {h} {pb("le",6+tv-2*other,productivity)})')
    return '\n'.join(lines+['(check-sat)','(get-model)'])+'\n'

def run(s):
    z=C.CDLL('libz3.so.4')
    def fn(name,res,args):
        x=getattr(z,name);x.restype=res;x.argtypes=args;return x
    p=C.c_void_p
    cfg=fn('Z3_mk_config',p,[])()
    ctx=fn('Z3_mk_context',p,[p])(cfg)
    cb=C.CFUNCTYPE(None,p,C.c_int)(lambda *_:None)
    fn('Z3_set_error_handler',None,[p,C.CFUNCTYPE(None,p,C.c_int)])(ctx,cb)
    v=fn('Z3_eval_smtlib2_string',C.c_char_p,[p,C.c_char_p])(ctx,s.encode()).decode()
    return v
if __name__=='__main__':
    a,i,t=map(int,sys.argv[1:])
    case=list(cases(a))[i]
    s=make(a,case,t)
    v=run(s)
    st=v.splitlines()[0]
    assert st in ('sat','unsat','unknown'),v[:1000]
    print(a,i,st,flush=True)
    if st=='sat':
        Path(f'witness-{a}-{i}.smt2').write_text(s)
        Path(f'witness-{a}-{i}.log').write_text(v)
