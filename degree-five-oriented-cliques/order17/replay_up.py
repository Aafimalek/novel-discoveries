from collections import defaultdict, deque
from rawcnf import encode
from solve import make
from cases import cases
from pathlib import Path
import argparse

def propagate(cnf):
    # Witness for RUP on the empty clause in the original, unsimplified input.
    # For each removed false literal decrement the remaining length.
    a={}; todo=deque(); occ=defaultdict(list); hints=[]; lens=[]
    for cid,c in enumerate(cnf,1):
        lens.append(len(c))
        for l in c:occ[l].append(cid)
        if not c:return [cid]
        if len(c)==1:todo.append(cid)
    while todo:
        cid=todo.popleft();c=cnf[cid-1]
        if any(a.get(abs(l))==l for l in c):continue
        left=[l for l in c if abs(l) not in a]
        if not left:return hints+[cid]
        if len(left)!=1:continue
        l,=left;a[abs(l)]=l;hints.append(cid)
        for f in occ[-l]:
            lens[f-1]-=1
            if lens[f-1]<=1:todo.append(f)
    return None


def verify_empty_rup(cnf,hints):
    """Replay the empty-clause addition from scratch, using only its hints."""
    assignment = set()
    for j,cid in enumerate(hints):
        if not 1 <= cid <= len(cnf):return False
        clause = cnf[cid-1]
        if any(l in assignment for l in clause):return False
        remaining = [l for l in clause if -l not in assignment]
        if not remaining:return j+1 == len(hints)
        if len(remaining) != 1:return False
        assignment.add(remaining[0])
    return False

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--out',type=Path,help='also write DIMACS and a one-line LRAT proof per unit-refuted case')
    args=p.parse_args()
    if args.out:args.out.mkdir(parents=True,exist_ok=True)
    count=0
    for a in (1,2):
        for i,c in enumerate(cases(a)):
            variables,F=encode(make(a,c,1))
            H=propagate(F)
            if H is None:continue
            if not verify_empty_rup(F,H):raise RuntimeError(f'bad RUP hints for {(a,i)}')
            count+=1
            if args.out:
                n=args.out/f'up-{a}-{i}'
                n.with_suffix('.cnf').write_text(f'p cnf {variables} {len(F)}\n'+''.join(' '.join(map(str,L))+' 0\n' for L in F))
                n.with_suffix('.lrat').write_text(f'{len(F)+1} 0 '+' '.join(map(str,H))+' 0\n')
    print(f'{count} of 253 base formulas refuted by checked unit propagation')
    if count!=147:raise RuntimeError('unexpected case or proof count')

if __name__=='__main__':main()
