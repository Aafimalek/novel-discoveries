const singerWitnessOrbits=()=>{
const points=Array.from({length:13},(_,i)=>i),D=[0,1,3,9],lines=points.map(l=>D.reduce((z,d)=>z|1<<((d+l)%13),0));
const pc=n=>{let i=0;while(n){n&=n-1;i++;}return i;};
const bitIndex=n=>31-Math.clz32(n);
const line=(a,b)=>lines.findIndex(l=>(l&(1<<a))&&(l&(1<<b)));
const point=(a,b)=>bitIndex(lines[a]&lines[b]);
const Q=[];
for(let a=0;a<13;a++)for(let b=a+1;b<13;b++)for(let c=b+1;c<13;c++)for(let d=c+1;d<13;d++){
 const m=(1<<a)|(1<<b)|(1<<c)|(1<<d);
 if(lines.every(l=>pc(l&m)<=2))Q.push(m);
}
const subs=m=>points.filter(p=>m&(1<<p));
const initial=Q.map(subs).find(v=>v[0]===0&&line(v[0],v[1])===0);
const recipe=[],knownP=new Set(initial),knownL=new Set();
while(knownP.size<13||knownL.size<13){
 const before=knownP.size+knownL.size;
 for(const p of knownP)for(const q of knownP)if(p<q){
  const l=line(p,q);
  if(!knownL.has(l)){knownL.add(l);recipe.push(["line",p,q,l]);}
 }
 for(const l of knownL)for(const m of knownL)if(l<m){
  const p=point(l,m);
  if(!knownP.has(p)){knownP.add(p);recipe.push(["point",l,m,p]);}
 }
 if(knownP.size+knownL.size===before)throw Error("frame did not generate plane");
}
const perms=[];
for(const dest of Q.filter(m=>m&1).map(subs))for(const b of dest)if(b!==0&&line(0,b)===0){
 for(const c of dest)if(c!==0&&c!==b){
  const d=dest.find(x=>x!==0&&x!==b&&x!==c);
  const P=Array(13).fill(-1),L=Array(13).fill(-1);
  initial.forEach((p,i)=>P[p]=[0,b,c,d][i]);
  for(const [kind,u,v,out] of recipe){
   if(kind==="point")P[out]=point(L[u],L[v]);else L[out]=line(P[u],P[v]);
  }
  if(new Set(P).size!==13||new Set(L).size!==13||L[0]!==0||
     !P.every((p,i)=>L.every((l,j)=>Boolean(lines[l]&(1<<p))===Boolean(lines[j]&(1<<i)))))
   throw Error("bad frame image");
  perms.push({P,L});
 }
}
if(new Set(perms.map(x=>x.P.join(","))).size!==perms.length||perms.length!==108)throw Error("automorphism count");
const pkey=new Set(perms.map(p=>p.P.join(",")));
for(const a of perms)for(const b of perms)
 if(!pkey.has(a.P.map(x=>b.P[x]).join(",")))throw Error("group not closed");
const onto=(m,p)=>{let z=0;while(m){const b=m&-m;m^=b;z|=1<<p[bitIndex(b)];}return z;};
const supports=new Set;
for(const q of Q){
 const h=(q>>1)|(lines.reduce((s,l,i)=>q&l?s:s|(1<<i),0)>>1<<12);
 let r=h;while(true){supports.add(r);if(!r)break;r=(r-1)&h;}
}
const orbit=(domain,images,key=x=>x)=>{
 const seen=new Set(), reps=[];
 for(const x of domain){
  if(seen.has(key(x)))continue;
  const h=[...new Set(perms.map(p=>key(images(x,p))))];
  for(const y of h)seen.add(y);
  reps.push({representative:x,size:h.length});
 }
 if(seen.size!==domain.length)throw Error("orbit coverage");
 return reps;
};
const SQ=orbit(Q,(q,p)=>onto(q,p.P));
const dim=Array.from({length:5},()=>Array(4).fill(0));
const H=orbit([...supports],(m,p)=>(onto((m&4095)<<1,p.P)>>1)|((onto((m>>12)<<1,p.L)>>1)<<12));
for(const h of H)dim[pc(h.representative&4095)][pc(h.representative>>12)]++;
const qid=new Map(Q.map((m,i)=>[m,i]));
const qi=perms.map(x=>Q.map(y=>qid.get(onto(y,x.P))));
const reps=[],seen=new Set();
for(let i=0;i<Q.length;i++)for(let j=i+1;j<Q.length;j++){
 if(seen.has(i*234+j))continue;
 const un=new Set(qi.map(m=>Math.min(m[i],m[j])*234+Math.max(m[i],m[j])));
 const or=new Set(qi.map(m=>m[i]*234+m[j]));
 for(const k of un)seen.add(k);
 reps.push({pair:[Q[i],Q[j]],size:un.size,orderedOrbit:or.size});
}
let BF=0,BO=0,BU=0;
for(const row of qi){
 let f=0,t=0;
 for(let i=0;i<row.length;i++){
  if(row[i]===i)f++;
  else if(i<row[i]&&row[row[i]]===i)t++;
 }
 BF+=f;BO+=f*(f-1);BU+=f*(f-1)/2+t;
}
if(BF!==108*7||BO!==108*582||BU!==108*318)throw Error("Burnside mismatch");
let ordered=0;const directSeen=new Set();
for(let i=0;i<Q.length;i++)for(let j=0;j<Q.length;j++)if(i!==j&&!directSeen.has(i*234+j)){
 ordered++;
 for(const m of qi)directSeen.add(m[i]*234+m[j]);
}
if(directSeen.size!==234*233||ordered!==reps.reduce((s,o)=>s+2*o.size/o.orderedOrbit,0))throw Error("ordered count");
const positive=lines.slice(1).reduce((n,m)=>n+pc(m>>1),0);
if(positive!==45)throw Error("positive count");
if(seen.size!==234*233/2||SQ.reduce((s,x)=>s+x.size,0)!==234||H.reduce((s,x)=>s+x.size,0)!==6754)throw Error("bad counts");
return {initial,recipe,perms:perms.length,Q:SQ,profiles:H.length,dim,ordered,unordered:reps.length,pairs:reps,largest:Math.max(...reps.map(x=>x.size))};
};
const result=singerWitnessOrbits();
if(result.perms!==108||result.Q.length!==7||result.profiles!==142||result.ordered!==582||result.unordered!==318)throw Error("unexpected orbit counts");
if(process.argv.includes('--all')) console.log(JSON.stringify(result));
else {const {pairs,...summary}=result;console.log(JSON.stringify(summary));}
