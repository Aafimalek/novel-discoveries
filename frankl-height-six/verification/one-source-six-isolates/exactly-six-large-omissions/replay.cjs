const holeRepresentatives=(n)=>{
const orbitRepresentatives=(n)=>{
 const tris=Array.from({length:64},(_,x)=>x).filter(x=>x.toString(2).replaceAll("0","").length===3);
 const perms=(xs)=>xs.length===0?[[]]:xs.flatMap((v,i)=>perms(xs.filter((_,j)=>i!==j)).map(p=>[v,...p]));
 const pp=perms([0,1,2,3,4,5]),seen=new Set, reps=[];
 const key=xs=>[...xs].sort((a,b)=>a-b).join(",");
 const dfs=(start,chosen)=>{if(chosen.length<n){for(let i=start;i<tris.length;i++)dfs(i+1,[...chosen,tris[i]]);return;}if(seen.has(key(chosen)))return;reps.push(chosen);
 for(const p of pp)seen.add(key(chosen.map(x=>p.reduce((v,y,i)=>v|((x>>i&1)<<y),0))));
 };dfs(0,[]);return reps;
};

const rank4=15;
const perms=xs=>xs.length===0?[[]]:xs.flatMap((v,i)=>perms(xs.filter((_,j)=>i!==j)).map(p=>[v,...p]));
const pp=perms([0,1,2,3,4,5]), perm=(t,p)=>p.reduce((x,y,i)=>x|((t>>i&1)<<y),0);
const group=pp.filter(p=>perm(rank4,p)===rank4), seen=new Set(), extra=[];
const low=Array.from({length:64},(_,i)=>i).filter(i=>i.toString(2).replaceAll("0","").length===3);
const key=xs=>[...xs].sort((a,b)=>a-b).join(",");
function go(start,s){
 if(s.length<n-1){for(let i=start;i<low.length;i++)go(i+1,[...s,low[i]]);return;}
 if(s.filter(t=>(t&rank4)===t).length<3||seen.has(key(s)))return;
 extra.push([...s,rank4].sort((a,b)=>a-b));
 for(const p of group)seen.add(key(s.map(t=>perm(t,p))));
}
go(0,[]);return [...orbitRepresentatives(n),...extra];
};
const census=(holes)=>{
const U=63, one=[1,2,4,8,16,32],pc=Array.from({length:64},(_,x)=>x.toString(2).replaceAll("0","").length);
const pair=pc.flatMap((n,i)=>n===2?[i]:[]), low=[...one,...pair], index=new Map(low.map((x,i)=>[x,i]));
const top=pc.map((n,i)=>n>=3&&!holes.includes(i)), hi=Array(64).fill(0), children=pc.map((_,t)=>one.filter(x=>!(t&x)).map(x=>t|x));
for(let t=63;t>=0;t--)if(pc[t]>=2)hi[t]=(top[t]?1:0)+Math.max(0,...children[t].map(x=>hi[x]));
const pairRequired=pc.map((_,t)=>pair.reduce((r,x,i)=>r|((t&x)===x?1<<i:0),0));
const forbidden=new Set;
for(const hole of holes){
 const subs=[];for(let a=(hole-1)&hole;a>0;a=(a-1)&hole)if(pc[a]<3||top[a])subs.push(a);
 for(let i=0;i<subs.length;i++)for(let j=i+1;j<subs.length;j++)if((subs[i]|subs[j])===hole){
   const bits=[subs[i],subs[j]].reduce((m,x)=>m|(index.has(x)?1<<index.get(x):0),0);
   if(!bits)return {stats:{},survivors:[]};forbidden.add(bits);
 }
}
const bans=[...forbidden], base=42-holes.length, f0=one.map(x=>26-holes.filter(t=>t&x).length);
const Jset=pc.flatMap((n,i)=>n>=4?[i]:[]), stats={closed:0,noLow:0,repair:0,weighted:0,survives:0},survivors=[];
for(let bits=0;bits<32768;bits++){
 const d=[0,0,0,0,0,0];let b=base,badEmptySingles=0;
 for(let i=0;i<15;i++)if(bits>>i&1){const t=pair[i];b++;if(hi[t]===4)badEmptySingles|=t;for(let j=0;j<6;j++)if(t&one[j])d[j]++;}
 for(let singles=0;singles<64;singles++){
  if((bits&pairRequired[singles])!==pairRequired[singles])continue;
  const mask=(bits<<6)|singles;
  if(bans.some(f=>(mask&f)===f))continue;
  const n=b+pc[singles], m=one.map((x,i)=>n-2*(f0[i]+d[i]+Number(Boolean(singles&x))));
  const limit=Number(!(singles&badEmptySingles));
  for(let empty=0;empty<=limit;empty++){
   stats.closed++;
   const margins=m.map(x=>x+empty);
   if(margins.every(x=>x<=0)){stats.noLow++;continue;}
   if(margins.some((x,i)=>x>0&&margins.every((y,j)=>i===j||y<=-x))){stats.repair++;continue;}
   const present=top.slice();present[0]=Boolean(empty);for(let i=0;i<low.length;i++)present[low[i]]=Boolean(mask>>i&1);
   const chosen=pc.flatMap((_,t)=>present[t]?[t]:[]), h=hi.slice();
   for(let t=63;t>=0;t--)if(pc[t]<3)h[t]=Number(present[t])+Math.max(0,...children[t].map(x=>h[x]));
   const S=pc.flatMap((_,t)=>h[t]<6&&chosen.every(x=>present[t|x])?[t]:[]);
   let bad=false;
   for(const J of Jset){
    const size=pc[J];let E=0,A=0,valid=true;
    for(const t of S){
     const w=size-2*pc[J&t];if(w<=0)continue;
     if(h[t]===5)A+=w;else if(h[t]===4)E+=w;else {valid=false;break;}
    }
    const D=margins.reduce((a,x,i)=>a+((one[i]&J)?x:0),0);
    if(valid&&E<=size&&7*(size-E)-A>D){bad=true;break;}
   }
   if(bad){stats.weighted++;continue;}
   stats.survives++;survivors.push({holes,bits,singles,empty,p:n+empty,margins});
  }
 }
}
return {stats,survivors};
};
function runCensus(){
 const reps=holeRepresentatives(6);
 if(reps.length!==114||reps.filter(h=>h.includes(15)).length!==20)throw Error("bad hole orbit count");
 const rows=reps.map(holes=>({holes,...census(holes)}));
 const total={closed:0,noLow:0,repair:0,weighted:0,survives:0};
 for(const row of rows)for(const k of Object.keys(total))total[k]+=row.stats[k]??0;
 const expected={closed:1596509,noLow:1292111,repair:259753,weighted:44098,survives:547};
 if(JSON.stringify(total)!==JSON.stringify(expected))throw Error(JSON.stringify(total));
 return rows;
}
const matrix=q=>{
 const pc=x=>x.toString(2).replaceAll("0","").length,pair=Array.from({length:64},(_,x)=>x).filter(x=>pc(x)===2);
 const P=Array.from({length:64},(_,i)=>i).filter(n=>pc(n)>=3?!q.holes.includes(n):n===0?q.empty:pc(n)===1?!!(q.singles&n):!!(q.bits&(1<<pair.indexOf(n))));
 const margins=[1,2,4,8,16,32].map(x=>P.length-2*P.filter(t=>t&x).length);
 if(P.length!==q.p||JSON.stringify(margins)!==JSON.stringify(q.margins))throw Error("profile counts");
 const h=Array(64).fill(0);for(let i=63;i>=0;i--)h[i]=Number(P.includes(i))+Math.max(0,...[1,2,4,8,16,32].filter(x=>!(x&i)).map(x=>h[i|x]));
 const S=Array.from({length:64},(_,i)=>i).filter(n=>h[n]<6&&P.every(b=>P.includes(b|n)));const n=S.length+1,A=[],b=[];
 const add=(map,r)=>{const a=Array(n).fill(0);for(const [i,v] of map)a[i]+=v;A.push(a);b.push(r);};
 add([[S.indexOf(63),-1],[n-1,1]],-7);
 add(S.map((_,i)=>[i,-1]),-q.p);
 for(let i=0;i<6;i++)add(S.map((t,j)=>[j,(t>>i&1)?1:-1]),q.margins[i]);
 S.forEach((t,j)=>{if(h[t]===4)add([[j,1],[n-1,-1]],7);if(h[t]===5)add([[j,1]],1);});
 S.forEach((t,i)=>S.forEach((u,j)=>{if(i>=j||h[t]<4||h[u]<4)return;const to=S.indexOf(t|u);if(to<0)throw Error("union absent");if(h[t]===5&&h[u]===5)add([[i,1],[j,1],[to,-1]],1);else add([[i,1],[j,1],[to,-1],[n-1,-1]],7);}));
 return {n,A,b};
};
const multiply = (a,b) => a.reduce((s,x,i)=>s+BigInt(x)*BigInt(b[i]),0n);
function verify(profile, cert) {
 const {n,A,b}=matrix(profile);
 const z=Array(b.length).fill(0);
 for(const [i,x] of cert.z){
   if(!Number.isSafeInteger(i)||i<0||i>=b.length||!Number.isSafeInteger(x)||x<=0||z[i])throw Error("bad multiplier");
   z[i]=x;
 }
 const rhs=multiply(z,b);
 if(rhs!==BigInt(cert.rhs)||rhs>=0n)throw Error("bad right-hand side");
 for(let j=0;j<n;j++)if(multiply(z,A.map(a=>a[j]))<0n)throw Error("bad coefficient");
}

const bitsize=x=>x.toString(2).replaceAll("0","").length;
const pair=Array.from({length:64},(_,x)=>x).filter(x=>bitsize(x)===2);
const perms=xs=>xs.length===0?[[]]:xs.flatMap((x,i)=>perms(xs.filter((_,j)=>j!==i)).map(r=>[x,...r]));
const pp=perms([0,1,2,3,4,5]);
const perm=(mask,p)=>p.reduce((out,y,i)=>out|((mask>>i&1)<<y),0);
const hkey=xs=>[...xs].sort((a,b)=>a-b).join(",");
const key=q=>q.bits*128+q.singles*2+q.empty;

const representatives=(holes,survivors)=>{
 const aut=pp.filter(p=>hkey(holes.map(t=>perm(t,p)))===hkey(holes));
 const k=q=>Math.min(...aut.map(p=>key({
   bits:pair.reduce((o,t,i)=>o|((q.bits>>i&1)<<pair.indexOf(perm(t,p))),0),
   singles:perm(q.singles,p),empty:q.empty})));
 return new Map(survivors.map(q=>[k(q),q]));
};

const pairCut=q=>{
 const pc=x=>x.toString(2).replaceAll("0","").length;
 const pair=Array.from({length:64},(_,t)=>t).filter(t=>pc(t)===2);
 const P=Array.from({length:64},(_,t)=>t).filter(t=>pc(t)>=3?!q.holes.includes(t):t===0?q.empty:pc(t)===1?Boolean(q.singles&t):Boolean(q.bits&(1<<pair.indexOf(t))));
 const h=Array(64).fill(0);for(let t=63;t>=0;t--)h[t]=Number(P.includes(t))+Math.max(0,...[1,2,4,8,16,32].filter(x=>!(x&t)).map(x=>h[t|x]));
 const safe=Array.from({length:64},(_,t)=>t).filter(t=>P.every(p=>P.includes(p|t)));
 for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){
  const forbidden=(1<<i)|(1<<j);
  const u=safe.reduce((s,t)=>t&forbidden?s:s|t,0);
  if(h[u]>=4&&-(q.margins[i]+q.margins[j])>2*pc(u))return {i,j,u,h:h[u],delta:-(q.margins[i]+q.margins[j])/2};
 }
 return null;
};
function verifyAll(rows, packed){
 const certs=new Map(packed.map(([holes,bits,singles,empty,rhs,z])=>[
   holes+"/"+key({bits,singles,empty}),
   {rhs,z:z.split(".").map(s=>s.split(":").map(x=>parseInt(x,36)))}
 ]));
 if(certs.size!==37||packed.length!==37)throw Error("bad certificate count");
 let labelPair=0,orbits=0,orbitPair=0,checked=0;
 for(const r of rows){
   labelPair+=r.survivors.filter(pairCut).length;
   for(const q of representatives(r.holes,r.survivors).values()){
     orbits++;
     if(pairCut(q)){orbitPair++;continue;}
     const k=q.holes.join(",")+"/"+key(q), cert=certs.get(k);
     if(!cert)throw Error("missing certificate "+k);
     verify(q,cert);
     certs.delete(k);
     checked++;
   }
 }
 if(certs.size||labelPair!==473||orbits!==218||orbitPair!==181||checked!==37)
   throw Error(JSON.stringify({labelPair,orbits,orbitPair,checked}));
 return {labelPair,orbits,orbitPair,checked};
}

const certData=[["7,11,13,14,19,35",29440,48,0,-56,"0:8.2:1.3:1.4:2.5:2.6:1.7:1.8:2.b:2.t:4.17:2.28:2.2d:2.38:2.41:2.5h:2"],["7,11,13,14,19,35",31488,48,0,-282,"0:1c.2:5.3:7.4:c.5:c.6:5.7:7.8:e.b:2.u:o.18:2.1c:4.1g:4.1r:2.1y:4.2a:4.2b:4.2f:6.2j:4.35:8.3c:4.3d:a.48:6.4s:a.5q:6.71:c"],["7,11,13,14,19,35",31616,48,0,-36,"0:8.2:1.3:1.4:2.5:2.6:1.7:1.8:6.9:2.c:2.g:2.o:2.w:4.23:2.37:2.3c:2.4b:2.56:2.6s:2.77:2"],["7,11,13,14,19,35",31552,48,0,-117,"0:m.2:3.3:3.4:5.5:5.6:3.7:3.8:8.b:8.v:a.1i:4.1u:6.2i:2.32:4.3a:4.3v:1.4e:3.5l:1.5v:2.5w:6.5z:2.6e:2.7t:6"],["7,11,13,19,21,35",25376,24,0,-67,"0:8.2:1.3:1.4:2.5:1.6:1.7:2.8:2.e:4.i:2.1c:2.1r:1.1v:1.2p:2.3k:2.53:1.54:1.5j:1"],["7,11,13,19,21,35",25504,24,0,-280,"0:10.2:3.3:6.4:9.5:4.6:5.7:9.8:4.f:i.j:6.11:4.1e:8.1i:2.1x:6.2c:4.2t:6.3q:4.3w:2.4a:8.5u:6.5z:4.63:2.69:6"],["7,11,13,19,21,35",25520,24,0,-562,"0:2e.2:7.3:g.4:k.5:a.6:a.7:n.8:18.9:k.h:1a.1m:a.1s:6.1v:6.28:4.2c:a.2o:a.2s:4.39:g.3f:c.3v:a.42:g.59:2.5f:g.5t:a.7c:2.7d:8.7i:6.7m:6.7s:e.87:6"],["7,11,13,19,21,35",29440,48,0,-65,"0:8.2:1.3:1.4:2.5:2.6:1.7:1.8:2.a:2.s:4.15:2.1m:1.24:1.2i:2.3c:1.3v:1.3w:1.58:2"],["7,11,13,19,21,35",29568,48,0,-345,"0:1c.2:5.3:7.4:c.5:c.6:7.7:5.8:2.a:e.t:o.14:4.17:a.1e:8.1p:1.20:4.23:4.27:1.2f:4.2g:4.2m:2.3g:4.3h:a.41:9.5e:c.5y:6"],["7,11,13,19,21,35",29472,16,0,-176,"0:q.2:2.3:5.4:6.5:6.6:1.7:6.e:8.g:8.u:8.10:2.1a:2.1g:a.2a:4.2n:c.3b:2.3l:2.46:4.57:4.5l:2.65:4.6k:4.6l:2.6v:2.70:2.8s:2"],["7,11,13,19,21,35",29600,16,0,-454,"0:1y.2:6.3:g.4:d.5:d.6:6.7:g.g:w.i:q.15:e.1h:i.1o:6.1u:i.25:c.2b:e.2w:2.36:a.3k:q.49:c.4o:2.55:k.68:o.7q:6.83:6.85:c.86:2.ad:4"],["7,11,13,19,21,35",30464,48,0,-4036,"0:fo.2:1n.3:2a.4:3x.5:3x.6:1f.7:2i.8:3g.a:3i.t:7u.16:1s.1a:g.1e:26.1o:s.27:2i.2f:12.2l:g.2m:2u.32:g.3g:2.3h:3a.3p:1a.41:20.5d:3a.5h:o.6a:38.6n:g"],["7,11,13,19,21,35",30592,48,0,-142,"0:m.2:3.3:3.4:5.5:5.6:3.7:3.8:6.a:a.u:a.18:4.1g:2.1q:4.1s:2.2q:2.3m:2.47:4.48:2.5m:2.5n:4.5q:4.64:6.71:2"],["7,11,13,19,21,35",31488,48,0,-363,"0:1c.2:5.3:7.4:c.5:c.6:5.7:7.8:e.a:2.t:o.16:2.1a:4.1e:4.1o:3.1v:4.27:3.2f:8.2l:4.2m:a.3g:1.3h:a.41:a.5h:6.6a:c"],["7,11,13,19,21,35",31616,48,0,-382,"0:1s.2:5.3:b.4:g.5:g.6:8.7:8.8:14.9:a.v:w.18:2.1x:4.20:2.24:6.28:a.2q:2.2y:6.32:2.3a:6.3b:e.3h:6.3i:6.46:2.4d:a.4e:a.4z:a.6f:a.6i:6.7t:e.8a:4"],["7,11,13,19,22,35",21280,20,0,-76,"0:8.2:1.3:1.4:1.5:2.6:1.7:2.8:2.c:4.i:2.19:2.1v:2.2p:2.44:2.4l:2"],["7,11,13,19,22,35",21344,20,0,-404,"0:1c.2:7.3:5.4:5.5:c.6:7.7:c.8:e.d:o.j:2.11:4.1b:2.1i:4.1r:4.1x:6.1y:4.2j:8.2t:6.37:4.3q:4.3t:c.4v:6.5b:a.7j:4"],["7,11,13,19,22,35",29440,48,0,-65,"0:8.2:1.3:1.4:2.5:2.6:1.7:1.8:2.a:2.s:4.15:2.1m:1.24:1.2i:2.3c:1.3v:1.3w:1.58:2"],["7,11,13,19,22,35",29504,48,0,-341,"0:1c.2:7.3:5.4:c.5:c.6:7.7:5.8:2.a:e.t:o.14:4.17:a.1e:8.1o:1.21:4.24:4.27:1.2f:4.2g:4.2m:2.3h:9.41:9.42:5.5e:c.5y:6"],["7,11,13,19,22,35",29472,4,0,-166,"0:q.2:3.3:4.4:1.5:6.6:6.7:6.a:8.e:8.n:8.12:2.1a:2.1k:a.23:6.2x:4.3b:2.3c:2.3w:c.4j:4.4m:4.57:4.5l:6.65:4"],["7,11,13,19,22,35",31488,48,0,-3990,"0:fo.2:2a.3:1n.4:3x.5:3x.6:1f.7:2i.8:3g.a:3i.t:7u.16:1s.1a:g.1e:26.1p:s.28:2i.2f:12.2l:g.2m:2u.35:1q.3h:1k.3p:g.41:3a.42:2.5d:3a.5h:o.64:g.6a:38"],["7,11,13,19,22,35",31552,48,0,-142,"0:m.2:3.3:3.4:5.5:5.6:3.7:3.8:4.a:c.u:a.18:4.1g:4.1r:4.1s:2.3l:4.3m:2.48:2.5m:2.5n:6.5q:2.64:6.71:2"],["7,11,13,19,22,35",31264,40,0,-359,"0:1c.2:5.3:7.4:c.5:5.6:c.7:7.8:a.c:6.p:o.1a:4.1i:a.1q:3.1v:4.23:3.2c:a.2l:4.3s:4.3t:4.4h:1.4i:a.50:a.6a:8.6b:6"],["7,11,13,19,22,35",31280,40,0,-370,"0:1s.2:5.3:b.4:g.5:8.6:g.7:8.8:14.9:a.r:w.1m:2.1s:6.24:6.2c:a.2q:2.2y:8.38:6.3i:a.3p:4.3v:g.5b:4.5c:6.5x:2.60:a.61:a.6j:4.6n:6.7t:g.8a:4"],["7,11,13,19,35,49",29440,48,0,-67,"0:8.2:1.3:1.4:2.5:2.6:1.7:1.8:2.b:2.u:4.18:2.1q:1.28:1.2c:1.2d:1.39:2.42:1.5z:2"],["7,11,13,19,35,49",31488,48,0,-359,"0:1c.2:5.3:7.4:c.5:c.6:5.7:7.8:e.b:2.v:o.19:2.1d:4.1h:4.1r:3.1s:a.2b:1.2f:2.2k:4.2n:4.36:8.3d:4.3e:a.48:9.69:6.7h:c"],["7,11,13,19,35,49",31616,48,0,-406,"0:20.2:2.3:g.4:i.5:i.6:9.7:9.8:g.c:4.x:10.1a:e.1d:4.1i:6.24:e.28:8.2c:e.2m:4.2n:4.2v:e.33:a.3b:4.43:a.44:4.4b:e.4c:4.4s:8.50:c.57:4.79:8.7c:4.89:2.8c:4"],["7,11,13,19,35,50",29440,48,0,-67,"0:8.2:1.3:1.4:2.5:2.6:1.7:1.8:2.b:2.u:4.18:2.1q:1.28:1.2c:2.39:2.4m:1.5z:2"],["7,11,13,19,35,50",30464,48,0,-355,"0:1c.2:7.3:5.4:c.5:c.6:5.7:7.8:6.b:a.v:o.19:a.1d:4.1h:4.1s:a.2f:5.2z:9.3d:4.3e:a.3x:4.48:1.4f:4.65:8.69:6.7h:4"],["7,11,13,19,35,50",30528,48,0,-138,"0:o.2:4.3:2.4:6.5:6.6:3.7:3.8:g.9:4.x:c.20:2.28:2.2c:4.2n:4.3b:2.3t:2.3w:4.43:2.44:6.4b:2.4c:2.4w:2.5f:2.5n:2.79:4.7c:2.92:6"],["7,11,13,14,15,19",29440,48,0,-43,"0:8.2:1.3:1.4:2.5:2.6:1.7:1.8:2.b:2.u:4.18:2.2b:2.2f:1.2y:1.3d:2.47:1.4j:2.5q:2"],["7,11,13,14,15,19",29568,48,0,-308,"0:1u.2:a.3:a.4:d.5:d.6:a.7:a.8:w.b:10.g:8.v:q.1a:6.1i:2.1u:e.24:2.2d:4.2i:c.2k:6.32:2.3i:4.3v:6.44:2.50:6.5b:2.5w:k.5z:6.6i:c.7u:e"],["7,11,13,14,15,19",31488,48,0,-213,"0:1c.2:5.3:7.4:c.5:c.6:5.7:7.8:6.b:a.v:o.19:a.1d:4.1i:4.1u:3.24:1.2e:a.2p:1.32:9.3g:4.3i:a.44:9.4d:5.4j:4.4m:3.5u:8.5z:6.7c:4"],["7,11,13,14,15,19",31616,48,0,-2372,"0:iu.2:2s.3:2y.4:3p.5:3p.6:2s.7:2y.8:cy.9:9g.c:9g.g:20.x:7e.29:c.2e:1o.2q:5k.3b:c.3f:1u.3h:1u.3r:2.40:1u.48:1i.4f:c.4h:6.4u:1i.54:1e.5e:16.66:c.69:c.6d:2.6z:5e.7h:i.7m:3w.8z:5w"],["7,11,13,14,15,19",31552,48,0,-282,"0:1u.2:a.3:a.4:d.5:d.6:a.7:a.8:y.b:y.w:q.1k:6.1w:k.2l:6.2n:6.36:2.37:6.3e:6.40:6.4a:4.4j:4.5j:2.65:k.68:6.6n:6.6s:8.85:k"],["7,11,13,14,15,19",32512,48,0,-822,"0:5o.2:t.3:y.4:13.5:13.6:p.7:12.8:2s.b:1y.w:26.1e:8.1f:i.1w:1g.22:g.2l:q.2n:e.2s:2.36:g.3d:2.3k:8.3l:i.3n:s.40:a.43:8.46:8.4a:2.4j:4.4k:a.4n:6.5b:i.63:o.68:1e.7n:1i.7q:m"],["7,11,13,14,15,19",32640,48,0,-1168,"0:b6.2:1j.3:1w.4:26.5:26.6:1j.7:1w.8:7e.9:64.c:4a.y:4c.2c:q.2s:2.2t:2y.30:q.35:2.3j:1e.3l:16.3w:i.4d:k.4l:q.4n:1a.50:i.5k:1a.5l:k.5o:4.6e:q.76:2i.79:1s.7c:2.7r:8.7x:30.9c:1m.9d:26"]];
const rows=runCensus();
console.log(JSON.stringify({patterns:rows.length, ...verifyAll(rows, certData)}));
