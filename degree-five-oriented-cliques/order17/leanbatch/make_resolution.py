"""Emit a Lean kernel proof from an ordinary resolution DAG."""
import argparse,json
from pathlib import Path
def generate(src):
    C={int(k):v for k,v in src['clauses'].items()}
    O={int(k):v for k,v in src['ops'].items()}
    orig=sorted({abs(l) for c in C.values() for l in c})
    V={l:j for j,l in enumerate(orig)}
    init=[j for j in sorted(O) if O[j][0]=='input']
    def cl(c):
        return '['+', '.join(f"({V[abs(l)]}, {'true' if l>0 else 'false'})" for l in c)+']'
    txt=[Path(__file__).with_name('ResolutionBase.lean').read_text(),
         '-- Input CNF core selected from original unprocessed case (1,29).',
         'def resolutionCore : CNF Nat := [',
         '  '+',\n  '.join(cl(C[j]) for j in init),' ]','',
         'set_option maxRecDepth 100000 in',
         'set_option maxHeartbeats 0 in',
         'theorem checkedNonUnitCore : resolutionCore.Unsat := by',
         '  intro asg',
         '  cases hs : resolutionCore.eval asg with',
         '  | false => rfl',
         '  | true =>',
         '    exfalso',
         '    have hcl : ∀ c ∈ resolutionCore, CNF.Clause.eval asg c = true :=',
         '      List.all_eq_true.mp hs']
    for j in sorted(O):
        op,*args=O[j]
        txt.append(f'    let c{j} : CNF.Clause Nat := {cl(C[j])}')
        if op=='input':
            txt.append(f'    have h{j} := hcl c{j} (by decide)')
        elif op=='weaken':
            k,=args
            txt.append(f'    have h{j} := eval_weaken asg c{k} c{j} h{k} (by decide)')
        else:
            assert op=='resolve'
            l,r,v=args
            txt.extend([f'    have h{j} := eval_resolve asg {V[v]} c{l} c{r} c{j}',
                        f'      h{l} h{r} (by decide) (by decide)'])
    k=src['root']
    assert C[k]==[]
    txt.extend([f'    change false = true at h{k}',f'    contradiction',
                '', '#print axioms checkedNonUnitCore',''])
    return '\n'.join(txt)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('input',type=Path);p.add_argument('output',type=Path)
    q=p.parse_args()
    q.output.write_text(generate(json.loads(q.input.read_text())))
