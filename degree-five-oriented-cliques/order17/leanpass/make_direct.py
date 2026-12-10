"""Generate a kernel proof by explicit Boolean unit propagation."""
from pathlib import Path
from cases import cases
from solve import make
from rawcnf import encode
from replay_up import propagate
from trim_unit import dependencies
import sys

def build():
    _,raw=encode(make(1,list(cases(1))[40],1))
    hints=dependencies(raw,propagate(raw))
    var={u:i for i,u in enumerate(sorted({abs(l) for j in hints for l in raw[j-1]}))}
    indexes={old:i for i,old in enumerate(sorted(hints))}
    def cl(C):
        return "["+", ".join(f"({var[abs(l)]}, {'true' if l>0 else 'false'})" for l in C)+"]"
    head='''import Std.Tactic.BVDecide.LRAT.Checker

open Std.Sat Std.Tactic.BVDecide

-- Real dependency core, transported to dense variable numbering.
def compactCNF : CNF Nat := [
  '''+',\n  '.join(cl(raw[i-1]) for i in sorted(hints))+'\n]\n\n'
    body=['set_option maxRecDepth 100000 in','set_option maxHeartbeats 0 in',
          'theorem directOrder17Core : compactCNF.Unsat := by',
          '  intro a',
          '  cases hs : compactCNF.eval a with',
          '  | false => rfl',
          '  | true =>',
          '    exfalso',
          '    have hcl : ∀ c ∈ compactCNF, CNF.Clause.eval a c = true :=',
          '      List.all_eq_true.mp hs']
    assigned={}
    for n,j in enumerate(hints):
        C=raw[j-1]
        premises=list(dict.fromkeys(assigned[-l] for l in C if -l in assigned))
        rem=[l for l in C if -l not in assigned]
        body.append(f'    have h{n} := hcl {cl(C)} (by decide)')
        simp=', '.join(['CNF.Clause.eval']+premises)
        if rem:
            assert len(rem)==1
            l=rem[0]
            body.append(f"    have u{n} : a {var[abs(l)]} = {'true' if l>0 else 'false'} := by")
            body.append(f'      simpa [{simp}] using h{n}')
            assigned[l]='u'+str(n)
        else:
            assert n==len(hints)-1
            body.append(f'    simp [{simp}] at h{n}')
    return (head+'\n'.join(body)+'\n\n#print axioms directOrder17Core\n',
        head+'def compactLRAT : Array LRAT.IntAction := #[.addEmpty '+str(len(hints)+1)+' #['
        +', '.join(str(indexes[j]+1) for j in hints)+']]\n\n'
        +'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'
        +'theorem kernelOrder17Core : compactCNF.Unsat :=\n  LRAT.check_sound compactLRAT compactCNF (by decide +kernel)\n\n'
        +'#print axioms kernelOrder17Core\n')
if __name__=='__main__':
    for path,txt in zip(sys.argv[1:],build()):
        Path(path).write_text(txt)
