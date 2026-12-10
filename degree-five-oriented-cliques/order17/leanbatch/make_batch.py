"""Generate independent Lean proofs for the original unit-refutation cores."""
from pathlib import Path
from cases import cases
from solve import make
from rawcnf import encode
from replay_up import propagate
from trim_unit import dependencies
import argparse
import json

def theorem_text(a,j,raw,hints):
    var={u:i for i,u in enumerate(sorted({abs(l) for q in hints for l in raw[q-1]}))}
    name=f'unitCore_{a}_{j}'
    def cl(c):
        return '['+', '.join(f"({var[abs(l)]}, {'true' if l>0 else 'false'})" for l in c)+']'
    cnf='[\n  '+',\n  '.join(cl(raw[k-1]) for k in sorted(hints))+'\n]'
    out=['import Std.Sat.CNF','open Std.Sat',
         f'def core : CNF Nat := {cnf}',
         'set_option maxRecDepth 100000 in','set_option maxHeartbeats 0 in',
         f'theorem {name} : core.Unsat := by',
         '  intro asg', '  cases hs : core.eval asg with',
         '  | false => rfl', '  | true =>', '    exfalso',
         '    have hcl : ∀ c ∈ core, CNF.Clause.eval asg c = true := List.all_eq_true.mp hs']
    known={}
    for n,k in enumerate(hints):
        C=raw[k-1]
        deps=list(dict.fromkeys(known[-l] for l in C if -l in known))
        rec=[l for l in C if -l not in known]
        out.append(f'    have h{n} := hcl {cl(C)} (by decide)')
        simps=', '.join(['CNF.Clause.eval']+deps)
        if rec:
            l,=rec
            out.append(f"    have u{n} : asg {var[abs(l)]} = {'true' if l>0 else 'false'} := by")
            out.append(f'      simpa [{simps}] using h{n}')
            known[l]='u'+str(n)
        else:
            if n!=len(hints)-1:raise ValueError('early conflict')
            out.append(f'    simp [{simps}] at h{n}')
    out+=['',f'#print axioms {name}','']
    return '\n\n'.join(out[:3])+'\n\n'+'\n'.join(out[3:]),name,sorted(var)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('shard',type=int)
    p.add_argument('shards',type=int)
    p.add_argument('out',type=Path)
    p.add_argument('--keys',type=Path,default=Path(__file__).with_name('unit-keys.txt'))
    args=p.parse_args()
    keys=[tuple(map(int,l.split())) for l in args.keys.read_text().splitlines()]
    if not 0<=args.shard<args.shards or len(set(keys))!=147 or len(keys)!=147:
        raise ValueError('invalid shard or manifest')
    args.out.mkdir(parents=True,exist_ok=True)
    cache={a:list(cases(a)) for a in (1,2)}
    rows=[]
    for a,j in keys[args.shard::args.shards]:
        _,F=encode(make(a,cache[a][j],1))
        H=propagate(F)
        if H is None:raise ValueError(f'no unit refutation for {(a,j)}')
        H=dependencies(F,H)
        s,name,original_vars=theorem_text(a,j,F,H)
        filename=f'Core{a}_{j}.lean'
        (args.out/filename).write_text(s)
        rows.append(dict(a=a,case=j,filename=filename,theorem=name,
                       source_clause_ids=sorted(H),original_dimacs_variables=original_vars))
    (args.out/'manifest.json').write_text(json.dumps(rows,sort_keys=True)+'\n')
    print(f'Generated {len(rows)} exact Lean inputs')
if __name__=='__main__':
    main()
