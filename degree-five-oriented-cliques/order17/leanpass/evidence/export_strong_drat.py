import ctypes as C, re, sys
from pathlib import Path
f = Path(sys.argv[1])
n=f.stem+'-pure'
src=f.read_text()
# Parse only the concrete SMT syntax emitted by triples17 and quad17.
def parse(tokens):
 t=next(tokens)
 if t!='(': return t
 xs=[]
 while True:
  t=next(tokens)
  if t==')':return tuple(xs)
  if t=='(':
   import itertools
   xs.append(parse(itertools.chain([t], tokens)))
  else: xs.append(t)
syms={}; clauses=[]
def atom(name):
 return syms.setdefault(name,len(syms)+1)
true=atom('const_true');clauses.append([true])
def AND(*ls):return -OR(*(-a for a in ls))
def OR(*ls):
 if any(x==true for x in ls):return true
 s=set(ls)-{-true}
 if not s:return -true
 if any(-x in s for x in s):return true
 ls=tuple(dict.fromkeys(x for x in ls if x!=-true))
 if len(ls)==1:return ls[0]
 e=atom(f'z{len(syms)}')
 for i in ls:clauses.append([e,-i])
 clauses.append([-e,*ls])
 return e
defs={}
def expr(t):
 if isinstance(t,str):
  return defs[t] if t in defs else true if t=='true' else -true if t=='false' else atom(t)
 e,*ys=t
 if isinstance(e,tuple):
  marker,op,k,*coef=e
  assert marker=='_' and set(coef)=={'1'}
  k=int(k)
  c=[true]+[-true]*(k+1)
  for y in ys:
   z=expr(y)
   c=[true]+[OR(c[i],AND(c[i-1],z)) for i in range(1,k+2)]
  return c[k] if op=='pbge' else -c[k+1] if op=='pble' else AND(c[k],-c[k+1])
 if e=='not':return -expr(ys[0])
 if e=='=>':return OR(-expr(ys[0]),expr(ys[1]))
 ls=[expr(y) for y in ys]
 if e=='or':return OR(*ls)
 if e=='and':return AND(*ls)
 if e=='=':
  a,b=ls
  return AND(OR(-a,b),OR(a,-b))
 raise ValueError(t)
for ln in src.splitlines():
 if ln.startswith('(define-fun '):
  _,nm,_,_,rhs=parse(iter(re.findall(r'\(|\)|[^()\s]+',ln)))
  defs[nm]=expr(rhs)
  continue
 if not ln.startswith('(assert '):continue
 p,c=parse(iter(re.findall(r'\(|\)|[^()\s]+',ln)))
 assert p=='assert'
 c=expr(c)
 if c!=true:clauses.append([c])
Path(n+'.cnf').write_text(f'p cnf {len(syms)} {len(clauses)}\n'+''.join(' '.join(map(str,x))+' 0\n' for x in clauses))
raw=clauses
units=set(x[0] for x in raw if len(x)==1)
while True:
 assert not any(-x in units for x in units)
 pre=[tuple(x for x in c if -x not in units) for c in raw if not any(x in units for x in c)]
 assert all(pre)
 new={x[0] for x in pre if len(x)==1}
 if not new:break
 units|=new
clauses=list(dict.fromkeys(tuple(sorted(c)) for c in pre))
Path(n+'.raw.cnf').write_text(Path(n+'.cnf').read_text())
Path(n+'.cnf').write_text(f'p cnf {len(syms)} {len(clauses)}\n'+''.join(' '.join(map(str,x))+' 0\n' for x in clauses))
def lit(i):return f'v{i}' if i>0 else f'(not v{-i})'
cmd=[f'(set-option :sat.drat.file {n}.drat)', '(set-option :timeout 16000)', '(set-option :sat.elim_vars false)', '(set-option :sat.scc false)', '(set-option :sat.scc.tr false)', '(set-option :sat.probing false)', '(set-option :sat.subsumption false)', '(set-option :sat.asymm_branch false)', '(set-option :sat.ate false)', '(set-option :sat.dyn_sub_res false)', '(set-option :sat.simplify.delay 1000000000)', '(set-option :sat.burst_search 1000000000)']
cmd+=[f'(declare-const v{i} Bool)' for i in range(1,len(syms)+1)]
cmd+=['(assert (or '+' '.join(map(lit,c))+'))' for c in clauses]
cmd+=['(check-sat-using sat)','(get-info :reason-unknown)']
z=C.CDLL('libz3.so.4')
def fn(name,res,args):
 x=getattr(z,name);x.restype=res;x.argtypes=args;return x
p=C.c_void_p
ctx=fn('Z3_mk_context',p,[p])(fn('Z3_mk_config',p,[])())
cb=C.CFUNCTYPE(None,p,C.c_int)(lambda *_:None)
fn('Z3_set_error_handler',None,[p,C.CFUNCTYPE(None,p,C.c_int)])(ctx,cb)
print(fn('Z3_eval_smtlib2_string',C.c_char_p,[p,C.c_char_p])(ctx,('\n'.join(cmd)).encode()).decode(),flush=True)
