#!/usr/bin/env python3
"""Stage ordinary kernel-checkable straight-line RUP polarity segments; no Lean."""
import argparse,gzip,json,hashlib,re
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('cnf',type=Path);p.add_argument('lrat',type=Path)
p.add_argument('out',type=Path);p.add_argument('--slot',type=int,default=9439)
p.add_argument('--raw-id',type=int,default=11658)
p.add_argument('--hint-count',type=int,default=681)
p.add_argument('--control-meta',type=Path,
               help='render the old archived metadata for byte comparison only')
a=p.parse_args()
orig_raw=11658
raw_name=str(a.raw_id)
a.out.mkdir(exist_ok=True,parents=True)
sha=lambda data:hashlib.sha256(data).hexdigest()
if a.control_meta is None:
 core=a.cnf.read_bytes(); trace=a.lrat.read_bytes()
 assert sha(core)=='1250abf3c7bab4709e3c5d22c4c57b0beb833052bf308092690668e7346ceb50'
 assert sha(trace)=='bc70268e380895a051d8a6c2b354a3af0dd39318d2e4595b321563d85257b101'
 head,*lines=core.splitlines()
 assert head.split()==[b'p',b'cnf',b'10646',b'8825'] and len(lines)==8825
 rows=[list(map(int,x.split()))[:-1] for x in lines]
 ids={i+1:i for i in range(len(rows))}
 live=set(ids); target=None; begin=0
 for ln in trace.splitlines(keepends=True):
  end=begin+len(ln);tokens=ln.split()
  if tokens[1]==b'd':
   dd=list(map(int,tokens[2:])); assert dd[-1]==0 and set(dd[:-1])<=live
   live.difference_update(dd[:-1])
  else:
   t=list(map(int,tokens));zero=t.index(0)
   i=t[0]; cl=t[1:zero]; hints=t[zero+1:-1]
   assert i not in ids and t[-1]==0 and all(h in live for h in hints)
   if len(rows)==a.slot:
    target=(i,cl,hints,begin,end);break
   ids[i]=len(rows);rows.append(cl);live.add(i)
  begin=end
 assert target is not None
 raw,cl,hs,begin,end=target
 source_core,source_trace=sha(core),sha(trace)
 assert (raw,len(hs))==(a.raw_id,a.hint_count)
else:
 assert (a.slot,a.raw_id,a.hint_count)==(9439,11658,681)
 saved=json.loads(a.control_meta.read_text())
 assert (saved['slot'],saved['raw_id'],saved['hints'])==(a.slot,a.raw_id,a.hint_count)
 source_core,source_trace=saved['core_sha256'],saved['trace_sha256']
 raw,cl=saved['raw_id'],saved['target_literals']
 begin,end=saved['archived_span']
 hs=[u['original_id'] for u in saved['units']]
 rows=[u['clause'] for u in saved['units']]
 ids=dict(zip(hs,range(len(hs))))
def lit(i):return f'(Sat.Literal.{"neg" if i<0 else "pos"} {abs(i)-1})'
def lc(xs):return '['+', '.join(map(lit,xs))+']'
def emit(n,s):(a.out/(n.replace('11658',raw_name)+'.lean')).write_text(re.sub(r'(?<=[A-Za-z_])11658',lambda m:raw_name,s.rstrip())+'\n')
prefix='''namespace Euler.C14.PolarityDraft
open Euler.C14.IndexedDraft
open Euler.C14.Production (rowAt)
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
'''
assign=list(cl);known={i:k for k,i in enumerate(assign)}
units=[]; used={}
for j,h in enumerate(hs):
 idx=ids[h] if a.control_meta is None else j
 src=rows[idx];slot=idx if a.control_meta is None else saved['units'][j]['earlier_slot']
 unk=[l for l in src if l not in known]
 assert len(unk)==(0 if j+1==len(hs) else 1)
 idxs=[known.get(l) for l in src]
 assert all(k is None or k<len(assign) for k in idxs)
 units.append(dict(hint_index=j,original_id=h,earlier_slot=slot,
                   bound=len(assign),clause=src,known_indexes=idxs,unit=unk[0] if unk else None))
 if unk:
  assign.append(-unk[0])
  known[-unk[0]]=len(assign)-1
assert len(assign)==len(cl)+len(hs)-1
if a.control_meta is not None:
 assert units==saved['units'] and assign==saved['assignments']
emit('C14Row11658PolarityDataDraft','import C14PolarityGenericDraft\n'+prefix+
  f'def target11658 : List Sat.Literal := {lc(cl)}\n'+
  'def propagated11658 : Array Sat.Literal := #[\n  '+
  ',\n  '.join(map(lit,assign[len(cl):]))+'\n]\n'+
  f'''def polarity11658 (i : Nat) : Sat.Literal :=
  if i < {len(cl)} then target11658[i]?.getD (Sat.Literal.pos 0)
  else propagated11658[i - {len(cl)}]?.getD (Sat.Literal.pos 0)

theorem actualTarget11658 : rowAt {a.slot} = target11658 := rfl

theorem init11658 (v : Sat.Valuation) (h : Falsified v target11658) :
    NegBelow v polarity11658 {len(cl)} := by
  intro i hi
  have hlen : target11658.length = {len(cl)} := rfl
  have within : i < target11658.length := hlen.symm ▸ hi
  rw [polarity11658, ite_eq_left hi, List.getElem?_eq_getElem within]
  exact h _ (List.getElem_mem within)

end Euler.C14.PolarityDraft''')
bridge=f'''    (base : Sat.Fmla) (v : Sat.Valuation)
    (ready : GoodBelow base rowAt {a.slot}) (hv : v.satisfies_fmla base)'''
def gen_unit(step):
 j,k=step['hint_index'],step['bound']; z=step['unit']; src=step['clause']
 args=' '.join('missing' if q is None else f'(_h {q} (by decide))' for q in step['known_indexes'])
 lookup=f'''  have satisfied : v.satisfies {lc(src)} :=
    ready {step['earlier_slot']} (by decide) v hv\n'''
 if z is None:
  return f'''theorem close11658{bridge}
    (_h : NegBelow v polarity11658 {k}) : False := by
{lookup}  exact satisfied {args}
'''
 return f'''theorem unit11658_{j}{bridge}
    (_h : NegBelow v polarity11658 {k}) : v.neg (polarity11658 {k}) := by
  have exactPolarity : polarity11658 {k} = {lit(-z)} := rfl
  rw [exactPolarity]
  apply forceComplement v {lit(z)}
  intro missing
{lookup}  exact satisfied {args}
'''
def balanced(ts):
 if len(ts)==1:return ts[0]
 mid=len(ts)//2
 return f'({balanced(ts[mid:])} ∘ {balanced(ts[:mid])})'
segments=[]
kept=[]
def step_proxy(u):
 # Count explicit literal arguments plus additional 64-slot blocks
 # reached by each normalized propagated polarity index.
 return len(u['clause']) + sum(max(0,j-len(cl))//64 for j in u['known_indexes'] if j is not None)
def isolate(u):
 return len(u['clause'])>=30 or step_proxy(u)>=110
late=[]
lo=0
while lo<len(hs)-1:
 hi=lo; cost=0
 limit=18 if lo<250 else 10 if lo<450 else 6
 while hi<len(hs)-1 and hi-lo<limit:
  u=units[hi]; w=step_proxy(u)
  if hi>lo and (isolate(u) or cost+w>(200 if lo<250 else 150)):break
  hi+=1; cost+=w
  if isolate(u):break
 assert hi>lo
 late.append((lo,hi))
 lo=hi
for lo,hi in kept+late:
 mod=f'C14Row11658PolaritySeg{lo:03}_{hi:03}Draft'
 steps=units[lo:hi]
 source='import C14Row11658PolarityDataDraft\n'+prefix
 source+='\n'.join(gen_unit(q) for q in steps)
 comps=[f'(extendNeg (unit11658_{q} base v ready hv))' for q in range(lo,hi)]
 source+=f'''\ntheorem segment11658_{lo}_{hi}{bridge} :
    NegBelow v polarity11658 {len(cl)+lo} → NegBelow v polarity11658 {len(cl)+hi} :=
  {balanced(comps)}

end Euler.C14.PolarityDraft
'''
 emit(mod,source)
 segments.append(dict(module=mod,lo=lo,hi=hi,theorem=f'segment11658_{lo}_{hi}',
                     premise_literals=sum(len(u['clause']) for u in steps),
                     polarity_index_proxy=sum(step_proxy(u) for u in steps)))
emit('C14Row11658PolarityTerminalDraft','import C14Row11658PolarityDataDraft\n'+prefix+
     gen_unit(units[-1])+'end Euler.C14.PolarityDraft')
lead=''.join('import '+s['module']+'\n' for s in segments)+'import C14Row11658PolarityTerminalDraft\n'
ct=balanced([f"({s['theorem']} base v ready hv)" for s in segments])
emit('C14Row11658PolarityComposeDraft',lead+prefix+f'''
theorem step11658 (base : Sat.Fmla) (ready : GoodBelow base rowAt {a.slot}) :
    base.proof (rowAt {a.slot}) := by
  rw [actualTarget11658]
  intro v hv
  apply satisfies_of_falsified_imp_false
  intro h
  have advance : NegBelow v polarity11658 {len(cl)} → NegBelow v polarity11658 {len(assign)} :=
    {ct}
  exact close11658 base v ready hv (advance (init11658 v h))

theorem slice11658 (base : Sat.Fmla) : Slice base rowAt {a.slot} {a.slot+1} :=
  extend (step11658 base)

#print axioms slice11658
end Euler.C14.PolarityDraft''')
# Tiny genuine module: exactly first hint, same production rowAt and prefix; not an asserted full split.
emit('C14Row11658FirstHintDraft','import C14Row11658PolarityDataDraft\n'+prefix+
     gen_unit(units[0]).replace('unit11658_0','firstHint11658')+
     '#print axioms firstHint11658\nend Euler.C14.PolarityDraft')
meta=dict(core_sha256=source_core,trace_sha256=source_trace,raw_id=raw,slot=a.slot,
          archived_span=[begin,end],target_literals=cl,hints=len(hs),segments=segments,
          assignments=assign,units=units)
for seg in segments:
 for field in ('module','theorem'):
  seg[field]=seg[field].replace('11658',raw_name)
(a.out/('row'+raw_name+'.json')).write_text(json.dumps(meta,indent=2)+'\n')
(a.out/'compile-order.txt').write_text('\n'.join(['C14Row'+raw_name+'PolarityDataDraft','C14Row'+raw_name+'FirstHintDraft',
                  *[s['module'] for s in segments],'C14Row'+raw_name+'PolarityTerminalDraft','C14Row'+raw_name+'PolarityComposeDraft'])+'\n')
print('Preserved',len(kept),'old segments and generated',len(late),'late segments plus 1 exact terminal conflict, raw ID',raw)
