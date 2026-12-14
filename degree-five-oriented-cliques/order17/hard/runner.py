"""Run one bounded search shard; never equate solver status with a proof."""
import argparse
from collections import defaultdict, deque
from itertools import combinations, permutations
import gzip
import hashlib
import json
from pathlib import Path
import resource
import shutil
import subprocess
from surplus import model
from surplus_cnf import encode
from split import split_input

P=Path(__file__).resolve().parent

def limited_file():
    resource.setrlimit(resource.RLIMIT_FSIZE, (256<<20,256<<20))

def check_witness(syms,cnf,log,units):
    fixed={abs(l):l>0 for l,_ in units}
    posed=dict(fixed)
    for line in log.splitlines():
        if not line.startswith('v '):continue
        for part in line[2:].split():
            lit=int(part)
            if lit==0:continue
            var=abs(lit)
            if var in fixed:continue
            if var in posed and posed[var]!=(lit>0):raise ValueError('inconsistent model')
            posed[var]=lit>0
    if not all(any(posed.get(abs(k))==(k>0) for k in c) for c in cnf):
        raise ValueError('model does not satisfy encoded input')
    edge={(i,j) for i,j in permutations(range(17),2)
          if posed.get(syms[f'a{i}_{j}'],False)}
    if len(edge)!=42 or any((j,i) in edge for i,j in edge):
        raise ValueError('invalid arcs')
    if [sum(i in e for e in edge) for i in range(17)] != [4]+[5]*16:
        raise ValueError('invalid degree sequence')
    for x,y in combinations(range(17),2):
        if not ((x,y) in edge or (y,x) in edge or
            any(((x,z) in edge and (z,y) in edge) or
                ((y,z) in edge and (z,x) in edge) for z in range(17))):
            raise ValueError(f'uncovered pair {(x,y)}')
    return sorted(edge)

def dimacs(syms,cnf):
    return (f'p cnf {len(syms)} {len(cnf)}\n'
            + ''.join(' '.join(map(str,row))+' 0\n' for row in cnf))

def simplify(cnf):
    """A checked unit prepass. Proof hints retain original clause numbering."""
    units=[]
    assignment={}
    occ=defaultdict(list)
    size=[]
    todo=deque()
    for cid,c in enumerate(cnf):
        size.append(len(c))
        if len(c)<=1:todo.append(cid)
        for l in c:occ[l].append(cid)
    while todo:
        cid=todo.popleft()
        c=cnf[cid]
        if any(assignment.get(abs(l))==l for l in c):continue
        unk=[l for l in c if abs(l) not in assignment]
        if not unk:return units,cid+1,None
        if len(unk)!=1:continue
        l=unk[0];assignment[abs(l)]=l;units.append((l,cid+1))
        for k in occ[-l]:
            size[k]-=1
            if size[k]<=1:todo.append(k)
    out=list(dict.fromkeys(tuple(l for l in c if abs(l) not in assignment)
                           for c in cnf if not any(assignment.get(abs(l))==l for l in c)))
    return units,None,out

def verify_units(cnf,units,conflict):
    assignment=set()
    for l,cid in units:
        c=cnf[cid-1]
        if (l not in c or l in assignment or -l in assignment or
            not all(-x in assignment for x in c if x!=l)):
            raise ValueError('invalid unit hint')
        assignment.add(l)
    if conflict is not None and not all(-x in assignment for x in cnf[conflict-1]):
        raise ValueError('invalid conflict hint')

def compress(path):
    with path.open('rb') as src, path.with_suffix(path.suffix+'.gz').open('wb') as raw:
        with gzip.GzipFile(fileobj=raw,mode='wb',mtime=0,compresslevel=1) as out:
            shutil.copyfileobj(src,out)
    path.unlink()

def one(a,i,b,opts,j=None):
    name=f'{a}-{i}-{b}' if j is None else f'{a}-{i}-{b}-{j}'
    prefix=opts.out/f'case-{name}'
    cn,pr=prefix.with_suffix('.cnf'),prefix.with_suffix('.lrat.gz' if j is not None else '.lrat')
    log,verifylog=prefix.with_suffix('.solver.log'),prefix.with_suffix('.check.log')
    syms,cnf=encode(model(a,i,b,1,True) if j is None else split_input(a,i,b,j))
    raw_text=dimacs(syms,cnf)
    units,conflict,reduced=simplify(cnf)
    verify_units(cnf,units,conflict)
    input_text=raw_text if conflict is not None else dimacs(syms,reduced)
    cn.write_text(input_text)
    proof_units=prefix.with_suffix('.units.json')
    proof_units.write_text(json.dumps({'units':units,'conflict':conflict})+'\n')
    info={'a':a,'case':i,'b':b,'variables':len(syms),'clauses':len(cnf),
          'raw_sha256':hashlib.sha256(raw_text.encode()).hexdigest(),
          'input_sha256':hashlib.sha256(input_text.encode()).hexdigest(),
          'unit_steps':len(units),'input_clauses':len(cnf) if reduced is None else len(reduced)}
    if j is not None:info['cube']=j
    if conflict is not None:
        pr=prefix.with_suffix('.lrat')
        pr.write_text(f'{len(cnf)+1} 0 '+ ' '.join(map(str,[cid for _,cid in units]+[conflict]))+' 0\n')
        q=subprocess.run([opts.checker,str(cn),str(pr)],capture_output=True,text=True,timeout=opts.check_seconds)
        verifylog.write_text(q.stdout+q.stderr)
        if q.returncode or 'c VERIFIED' not in q.stdout:raise RuntimeError('unit proof checker failed')
        info['result']='unsat_lrat_checked';compress(cn);compress(pr);return info
    mode='--lrat' if opts.lrat else '--no-lrat'
    try:
        with log.open('wb') as f:
            r=subprocess.run([opts.solver,'-q',mode,'--no-binary',str(cn),str(pr)],
                stdout=f,stderr=subprocess.STDOUT,timeout=opts.seconds,
                preexec_fn=limited_file)
    except subprocess.TimeoutExpired:
        info['result']='timeout'
    else:
        info['returncode']=r.returncode
        reported=log.read_text(errors='replace')
        if r.returncode==10:
            info['arcs']=check_witness(syms,cnf,reported,units)
            info['result']='witness_checked'
        elif r.returncode==20 and pr.is_file():
            decompressed=prefix.with_suffix('.verify.lrat') if j is not None else pr
            if j is not None:
                with gzip.open(pr,'rb') as src, decompressed.open('wb') as dst:
                    shutil.copyfileobj(src,dst)
            try:
                with verifylog.open('wb') as f:
                    q=subprocess.run([opts.checker,str(cn),str(decompressed)],stdout=f,
                        stderr=subprocess.STDOUT,timeout=opts.check_seconds)
                info['result']=('unsat_lrat_checked' if q.returncode==0 and
                    'c VERIFIED' in verifylog.read_text(errors='replace') else 'checker_failed')
            except subprocess.TimeoutExpired:
                info['result']='checker_timeout'
            finally:
                if j is not None:decompressed.unlink(missing_ok=True)
        else:info['result']='solver_failed_or_inconclusive'
    if info['result'] in ('unsat_lrat_checked','checker_timeout','checker_failed'):
        compress(cn)
        if j is None:compress(pr)
    elif info['result']!='witness_checked':
        cn.unlink()
        pr.unlink(missing_ok=True)
        proof_units.unlink()
    else:
        pr.unlink(missing_ok=True)
    return info

def main():
    p=argparse.ArgumentParser()
    p.add_argument('shard',type=int);p.add_argument('shards',type=int)
    p.add_argument('--out',type=Path,default=Path('results'))
    p.add_argument('--solver',default='cadical')
    p.add_argument('--checker',default='./lrat-check')
    p.add_argument('--seconds',type=int,default=180)
    p.add_argument('--check-seconds',type=int,default=50)
    p.add_argument('--lrat',action=argparse.BooleanOptionalAction,default=True)
    p.add_argument('--emit-only',action='store_true')
    p.add_argument('--split',action='store_true')
    opts=p.parse_args()
    if not 0<=opts.shard<opts.shards:raise SystemExit('invalid shard')
    jobs=[tuple(map(int,l.split())) for l in (P/('split-jobs.txt' if opts.split else 'hard-jobs.txt')).read_text().splitlines()]
    if len(jobs)!=len(set(jobs)):raise SystemExit('duplicate jobs')
    opts.out.mkdir(parents=True,exist_ok=True)
    with (opts.out/'results.jsonl').open('w') as record:
        for job in jobs[opts.shard::opts.shards]:
            a,i,b,*rest=job; j=rest[0] if rest else None
            if opts.emit_only:
                syms,cnf=encode(model(a,i,b,1,True) if j is None else split_input(a,i,b,j))
                path=opts.out/('case-'+'-'.join(map(str,job))+'.cnf')
                units,conflict,reduced=simplify(cnf)
                verify_units(cnf,units,conflict)
                path.write_text(dimacs(syms,cnf if reduced is None else reduced))
                continue
            row=one(a,i,b,opts,j)
            line=json.dumps(row,sort_keys=True)
            print(line,flush=True);print(line,file=record,flush=True)
            if row['result']=='witness_checked':break

if __name__=='__main__':main()
