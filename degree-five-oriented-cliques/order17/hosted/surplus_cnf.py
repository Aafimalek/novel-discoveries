import re

def encode(src):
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
   _,name,_,_,rhs=parse(iter(re.findall(r'\(|\)|[^()\s]+',ln)))
   defs[name]=expr(rhs)
   continue
  if not ln.startswith('(assert '):continue
  p,c=parse(iter(re.findall(r'\(|\)|[^()\s]+',ln)))
  assert p=='assert'
  c=expr(c)
  if c!=true:clauses.append([c])
 return syms,clauses
