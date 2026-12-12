"""Run bounded LRAT-producing search for every b branch of the ledger gaps."""
import argparse
import json
from pathlib import Path
from cases import cases
from weighted import possibilities
from runner import one

P=Path(__file__).resolve().parent

def jobs():
    for line in (P/'missing-parents.txt').read_text().splitlines():
        a,i=map(int,line.split())
        for b in sorted({b for b,_ in possibilities(a,list(cases(a))[i])}):
            yield a,i,b

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('shard',type=int);p.add_argument('shards',type=int)
    p.add_argument('--out',type=Path,default=Path('results'))
    p.add_argument('--solver',default='cadical');p.add_argument('--checker',default='./lrat-check')
    p.add_argument('--seconds',type=int,default=180);p.add_argument('--check-seconds',type=int,default=100)
    opts=p.parse_args(); opts.lrat=True
    if not 0<=opts.shard<opts.shards:raise SystemExit('invalid shard')
    J=list(jobs())
    if len(J)!=16 or len(set(J))!=16:raise RuntimeError('unexpected gap census')
    opts.out.mkdir(parents=True,exist_ok=True)
    with (opts.out/'results.jsonl').open('w') as record:
        for a,i,b in J[opts.shard::opts.shards]:
            r=one(a,i,b,opts)
            s=json.dumps(r,sort_keys=True)
            print(s,flush=True);print(s,file=record,flush=True)
            if r['result']=='witness_checked':break
