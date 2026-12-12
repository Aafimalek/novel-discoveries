"""Replay a downloaded first-pass shard from scratch, including its input hash."""
import argparse
from pathlib import Path
import gzip
import hashlib
import json
import subprocess
from tempfile import TemporaryDirectory
from hosted import dimacs, simplify, verify_units
from surplus import model
from surplus_cnf import encode

def sha(s):
    return hashlib.sha256(s).hexdigest()

def replay(src,checker,shard):
    from cases import cases
    from weighted import possibilities
    keys=[tuple(map(int,l.split())) for l in (Path(__file__).parent.parent.parent/'close'/'missing-parents.txt').read_text().splitlines()]
    jobs=[(a,i,b) for a,i in keys for b in sorted({b for b,_ in possibilities(a,list(cases(a))[i])})][shard::8]
    rows=[json.loads(l) for l in (src/'results.jsonl').read_text().splitlines()]
    if [(r['a'],r['case'],r['b']) for r in rows]!=jobs:
        raise ValueError('wrong or incomplete shard')
    count=0
    for row in rows:
        if row['result']!='unsat_lrat_checked':
            raise ValueError('shard contains an unresolved branch')
        a,i,b=[row[k] for k in ('a','case','b')]
        stem=src/f'case-{a}-{i}-{b}'
        syms,cnf=encode(model(a,i,b,1,True))
        units,conflict,reduced=simplify(cnf)
        verify_units(cnf,units,conflict)
        raw=dimacs(syms,cnf).encode()
        if sha(raw)!=row['raw_sha256']:raise ValueError('raw hash mismatch')
        inp=dimacs(syms,cnf if reduced is None else reduced).encode()
        if sha(inp)!=row['input_sha256']:raise ValueError('reduced hash mismatch')
        if gzip.open(stem.with_suffix('.cnf.gz'),'rb').read()!=inp:
            raise ValueError('archived input bytes differ from regenerated input')
        u=json.loads(stem.with_suffix('.units.json').read_text())
        if u!={'units':[list(k) for k in units],'conflict':conflict}:
            raise ValueError('archived unit trace differs')
        with TemporaryDirectory() as tmp:
            f=Path(tmp)/'input.cnf'; f.write_bytes(inp)
            p=Path(tmp)/'proof.lrat'; h=hashlib.sha256()
            with gzip.open(stem.with_suffix('.lrat.gz'),'rb') as left,p.open('wb') as right:
                while block:=left.read(1<<20):
                    h.update(block);right.write(block)
            out=subprocess.run([*checker,str(f),str(p)],text=True,capture_output=True,
                               timeout=600)
            if out.returncode or 'c VERIFIED' not in out.stdout:
                raise ValueError(f'LRAT unverified for {(a,i,b)}: {out.stdout}{out.stderr}')
        print(json.dumps({'shard':shard,'a':a,'case':i,'b':b,
                         'input_sha256':sha(inp),'proof_sha256':h.hexdigest(),
                         'result':'replayed','checker_output':out.stdout.strip()}),flush=True)
        count+=1
    print(f'{count} certificates replayed')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('shard',type=int)
    p.add_argument('input',type=Path);p.add_argument('checker',nargs=argparse.REMAINDER)
    a=p.parse_args()
    if not a.checker:
        p.error('expected an LRAT checker command')
    replay(a.input,a.checker,a.shard)
