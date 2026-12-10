"""Export a small real LRAT core and a Lean explicit-CNF smoke theorem."""
import argparse
from pathlib import Path
from itertools import count
from cases import cases
from rawcnf import encode
from solve import make
from replay_up import propagate, verify_empty_rup

def dependencies(cnf,hints):
    known={}
    dag={}
    for k,j in enumerate(hints):
        cs=cnf[j-1]; missing=[x for x in cs if -x not in known]
        dag[k]=[known[-x] for x in cs if -x in known]
        if k+1<len(hints):
            l,=missing
            assert l not in known
            known[l]=k
        else:assert not missing
    use=set()
    todo=[len(hints)-1]
    while todo:
        k=todo.pop()
        if k not in use:use.add(k);todo.extend(dag[k])
    ids=[hints[i] for i in sorted(use)]
    assert verify_empty_rup(cnf,ids)
    return ids

def smoke(path):
    C=[]
    for a in (1,2):
        for i,c in enumerate(cases(a)):
            _,f=encode(make(a,c,1))
            H=propagate(f)
            if H:
                T=dependencies(f,H)
                C.append((len(T),a,i))
        if C:break
    n,a,i=min(C)
    _,f=encode(make(a,list(cases(a))[i],1))
    H=dependencies(f,propagate(f))
    assert n==len(H) and len(H)==len(set(H))
    ids={old:new for new,old in enumerate(sorted(H),1)}
    # Exact original clause names remain in comments and no literals
    # are renumbered; CNF variable IDs are externally zero-based.
    def clause(c):
        return "["+", ".join(f"({abs(l)-1}, {'true' if l>0 else 'false'})" for l in c)+"]"
    path.write_text('import Std.Tactic.BVDecide.LRAT.Checker\n\n'
        +'open Std.Sat Std.Tactic.BVDecide\n\n'
        +f'-- Real unit core from anchor ({a}, {i}); source clauses: {sorted(H)}\n'
        +'def smokeCNF : CNF Nat := [\n  '+',\n  '.join(clause(f[j-1]) for j in sorted(H))+'\n]\n\n'
        +f'def smokeProof : Array LRAT.IntAction := #[.addEmpty {len(H)+1} #['
        +', '.join(str(ids[j]) for j in H)+']]\n\n'
        +'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'
        +'theorem checkedOrder17Core : smokeCNF.Unsat :=\n'
        +'  LRAT.check_sound smokeProof smokeCNF (by decide)\n\n'
        +'#print axioms checkedOrder17Core\n')
    print(a,i,n,len(f))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('output',type=Path)
    smoke(p.parse_args().output)
