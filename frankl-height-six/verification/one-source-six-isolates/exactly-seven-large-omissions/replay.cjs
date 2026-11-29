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


const rank4pair=[15,23], shared=15&23;
const subTriples=u=>Array.from({length:64},(_,t)=>t).filter(t=>bitsize(t)===3&&(t&u)===t&&t!==shared);
const aa=subTriples(15), bb=subTriples(23);
const aut2=pp.filter(p=>hkey(rank4pair.map(x=>perm(x,p)))===hkey(rank4pair));
const two=[],seen2=new Set();
for(const a of aa)for(const b of bb){
 const holes=[15,23,shared,...aa.filter(t=>t!==a),...bb.filter(t=>t!==b)].sort((x,y)=>x-y);
 if(seen2.has(hkey(holes))) continue;
 two.push(holes);
 for(const p of aut2)seen2.add(hkey(holes.map(t=>perm(t,p))));
}
const reps=[...holeRepresentatives(7),...two];
const n4=q=>q.filter(t=>bitsize(t)===4).length;
if(JSON.stringify([0,1,2].map(k=>reps.filter(r=>n4(r)===k).length))!=="[161,74,2]")throw Error("pattern count");

const data=[["7,11,13,14,19,21,35",29440,48,0,-63,[[0,8],[2,1],[3,1],[4,2],[5,2],[6,1],[7,1],[8,2],[10,2],[27,4],[46,2],[57,1],[74,1],[80,2],[114,1],[115,1],[133,1],[191,2]]],["7,11,13,14,19,21,35",29568,48,0,-331,[[0,48],[2,5],[3,7],[4,12],[5,12],[6,7],[7,5],[8,2],[10,14],[28,24],[38,4],[41,8],[48,10],[59,7],[76,1],[77,2],[83,4],[84,6],[112,2],[119,6],[120,6],[139,3],[168,12],[188,4],[216,2],[285,2],[308,4]]],["7,11,13,14,19,21,35",30464,48,0,-3872,[[0,564],[2,59],[3,82],[4,141],[5,141],[6,51],[7,90],[8,124],[10,126],[28,282],[40,40],[44,16],[48,102],[58,90],[76,28],[83,62],[89,16],[90,78],[119,2],[120,72],[139,118],[167,118],[181,16],[200,116],[201,24],[225,46],[238,16]]],["7,11,13,14,19,21,35",30592,48,0,-138,[[0,22],[2,3],[3,3],[4,5],[5,5],[6,3],[7,3],[8,8],[10,8],[29,10],[50,4],[61,4],[79,2],[87,4],[107,2],[125,4],[145,2],[175,2],[176,6],[179,2],[193,2],[226,6]]],["7,11,13,14,19,21,35",31488,48,0,-349,[[0,48],[2,5],[3,7],[4,12],[5,12],[6,5],[7,7],[8,10],[10,6],[28,24],[44,4],[48,10],[59,7],[76,1],[77,2],[83,10],[89,4],[90,4],[119,10],[120,4],[139,3],[167,4],[200,8],[201,6],[225,4]]],["7,11,13,14,19,21,35",31616,48,0,-360,[[0,64],[2,5],[3,11],[4,16],[5,16],[6,8],[7,8],[8,42],[9,4],[11,4],[30,32],[66,6],[73,6],[77,16],[87,8],[106,2],[113,6],[114,16],[120,6],[151,4],[152,10],[172,10],[203,14],[253,14],[254,2],[273,6],[337,6]]],["7,11,13,14,19,35,49",29440,48,0,-65,[[0,8],[2,1],[3,1],[4,2],[5,2],[6,1],[7,1],[8,2],[11,2],[29,4],[42,2],[60,2],[81,1],[99,1],[112,2],[140,1],[189,2]]],["7,11,13,14,19,35,49",31488,48,0,-345,[[0,48],[2,5],[3,7],[4,12],[5,12],[6,5],[7,7],[8,14],[11,2],[30,24],[43,2],[47,4],[51,4],[62,10],[68,4],[84,5],[103,5],[109,8],[116,4],[117,10],[131,4],[146,5],[198,6],[242,12]]],["7,11,13,14,19,35,49",31616,48,0,-134,[[0,24],[2,2],[3,4],[4,6],[5,6],[6,3],[7,3],[8,16],[12,4],[32,12],[69,2],[73,2],[77,2],[81,6],[91,4],[99,2],[107,2],[115,2],[120,2],[141,2],[142,4],[149,2],[173,2],[201,4],[232,6],[249,2],[297,4]]],["7,11,13,19,21,26,35",25376,24,0,-76,[[0,8],[2,1],[3,1],[4,2],[5,1],[6,1],[7,2],[8,2],[14,4],[17,2],[50,2],[63,2],[83,2],[128,2],[175,2]]],["7,11,13,19,21,35,37",29440,48,0,-65,[[0,8],[2,1],[3,1],[4,2],[5,2],[6,1],[7,1],[8,2],[10,2],[27,4],[46,2],[57,1],[73,1],[81,2],[114,1],[115,1],[134,1],[206,2]]],["7,11,13,19,21,35,37",31488,48,0,-274,[[0,36],[2,3],[3,6],[4,9],[5,9],[6,4],[7,5],[8,2],[10,8],[28,18],[41,4],[45,4],[48,8],[58,6],[84,4],[90,4],[91,2],[119,2],[120,4],[139,6],[185,6],[217,6],[238,4],[309,2]]],["7,11,13,19,21,35,37",31616,48,0,-548,[[0,86],[2,7],[3,20],[4,16],[5,23],[6,10],[7,10],[8,20],[9,44],[30,46],[50,6],[52,20],[67,6],[70,4],[106,14],[114,20],[115,8],[122,12],[134,4],[151,12],[153,10],[188,4],[238,26],[270,16],[287,2],[293,4],[380,6]]],["7,11,13,19,21,35,38",25376,24,0,-65,[[0,8],[2,1],[3,1],[4,2],[5,1],[6,1],[7,2],[8,2],[14,4],[18,2],[46,2],[61,1],[64,1],[93,2],[123,2],[176,2],[190,1]]],["7,11,13,19,21,35,38",25504,24,0,-359,[[0,48],[2,5],[3,7],[4,12],[5,5],[6,7],[7,12],[8,8],[15,24],[19,8],[36,4],[48,2],[52,10],[63,5],[67,5],[81,6],[88,8],[129,4],[134,6],[148,4],[153,6],[200,9],[216,8],[220,2],[270,2]]],["7,11,13,19,21,35,38",25520,24,0,-530,[[0,86],[2,7],[3,16],[4,20],[5,10],[6,10],[7,23],[8,44],[9,20],[17,46],[38,6],[56,4],[65,6],[77,20],[93,12],[97,2],[113,6],[119,12],[128,16],[134,20],[182,8],[201,20],[251,6],[253,14],[268,4],[273,6],[277,4],[308,6],[327,2]]],["7,11,13,19,21,35,42",29216,40,0,-74,[[0,8],[2,1],[3,1],[4,2],[5,1],[6,2],[7,1],[8,2],[12,2],[24,4],[50,2],[59,2],[78,2],[148,2],[206,2]]],["7,11,13,19,21,35,42",30240,40,0,-390,[[0,48],[2,7],[3,5],[4,12],[5,5],[6,12],[7,7],[8,2],[12,14],[25,24],[41,10],[45,4],[52,8],[61,10],[66,4],[90,12],[97,2],[104,4],[131,4],[132,6],[155,10],[217,4]]],["7,11,13,19,22,35,42",29216,40,0,-74,[[0,8],[2,1],[3,1],[4,2],[5,1],[6,2],[7,1],[8,2],[12,2],[24,4],[50,2],[59,2],[78,2],[148,2],[206,2]]],["7,11,13,19,22,35,42",30240,40,0,-394,[[0,48],[2,7],[3,5],[4,12],[5,5],[6,12],[7,7],[8,14],[12,2],[25,24],[41,2],[45,4],[52,4],[60,10],[61,4],[81,8],[97,6],[109,4],[131,4],[132,10],[173,10],[216,12]]],["7,11,13,14,15,19,21",29440,48,0,-50,[[0,8],[2,1],[3,1],[4,2],[5,2],[6,1],[7,1],[8,2],[10,2],[28,4],[40,2],[67,2],[90,2],[120,2],[139,2],[171,2]]],["7,11,13,14,15,19,21",29568,48,0,-514,[[0,90],[2,13],[3,15],[4,17],[5,17],[6,15],[7,13],[8,56],[10,44],[15,2],[29,34],[60,26],[87,8],[94,4],[107,4],[128,8],[136,8],[145,6],[146,4],[158,4],[161,4],[165,2],[169,4],[171,4],[176,4],[179,18],[197,12],[227,22]]],["7,11,13,14,15,19,21",30464,48,0,-960,[[0,156],[2,19],[3,29],[4,30],[5,30],[6,19],[7,29],[8,78],[10,90],[29,60],[41,2],[50,16],[60,38],[94,6],[107,2],[115,2],[124,14],[125,2],[128,22],[132,8],[145,8],[152,12],[174,36],[179,22],[209,24],[211,32]]],["7,11,13,14,15,19,21",30592,48,0,-2184,[[0,408],[2,58],[3,68],[4,78],[5,78],[6,61],[7,65],[8,220],[10,212],[30,156],[40,6],[43,26],[62,116],[89,6],[98,34],[111,20],[133,40],[142,26],[144,6],[151,40],[152,4],[159,14],[168,6],[173,16],[184,88],[187,50],[201,58],[206,72],[236,104]]],["7,11,13,14,15,19,21",31488,48,0,-280,[[0,48],[2,5],[3,7],[4,12],[5,12],[6,5],[7,7],[8,8],[10,8],[29,24],[41,8],[45,4],[50,4],[66,2],[80,8],[86,2],[92,4],[94,10],[115,10],[124,4],[145,10],[174,6],[179,6],[209,6],[236,2]]],["7,11,13,14,15,19,21",31616,48,0,-152,[[0,32],[2,4],[3,6],[4,6],[5,6],[6,5],[7,5],[8,16],[9,16],[11,16],[31,12],[51,2],[54,2],[68,2],[80,2],[90,8],[117,2],[118,2],[150,2],[157,2],[161,4],[170,2],[175,2],[187,2],[200,2],[212,6],[229,2],[234,6],[264,8],[266,2]]],["7,11,13,14,15,19,21",32512,48,0,-920,[[0,156],[2,19],[3,29],[4,30],[5,30],[6,19],[7,29],[8,56],[10,72],[30,60],[47,20],[52,20],[62,38],[89,2],[96,20],[98,2],[111,2],[120,2],[129,16],[133,22],[137,8],[151,6],[152,2],[158,12],[181,38],[187,18],[218,22],[221,36]]],["7,11,13,14,15,19,21",32640,48,0,-256,[[0,58],[2,7],[3,11],[4,11],[5,11],[6,8],[7,10],[8,22],[9,34],[11,28],[32,22],[44,2],[53,6],[56,6],[83,2],[93,14],[121,2],[122,2],[131,4],[163,8],[167,8],[172,4],[179,2],[194,2],[199,2],[204,2],[218,4],[221,6],[224,8],[238,14],[239,2],[275,6],[276,14]]],["7,11,13,14,15,19,35",29184,48,0,-56,[[0,8],[2,1],[3,1],[4,2],[5,2],[6,1],[7,1],[10,2],[16,2],[23,2],[27,4],[52,2],[56,2],[86,2],[133,2]]],["7,11,13,14,15,19,35",31232,48,0,-50,[[0,8],[2,1],[3,1],[4,2],[5,2],[6,1],[7,1],[10,2],[20,2],[24,2],[28,4],[36,2],[77,2],[90,2],[119,2],[200,2]]],["7,11,13,14,15,19,35",29312,48,0,-50,[[0,8],[2,1],[3,1],[4,2],[5,2],[6,1],[7,1],[10,2],[14,2],[17,2],[28,4],[36,2],[76,2],[90,2],[120,2],[171,2]]],["7,11,13,14,15,19,35",31360,48,0,-94,[[0,20],[2,3],[3,3],[4,4],[5,4],[6,3],[7,3],[8,14],[11,12],[15,2],[22,2],[26,6],[30,8],[64,4],[83,2],[87,4],[88,2],[134,2],[192,2],[203,6],[253,6]]],["7,11,13,14,15,19,35",31296,48,0,-125,[[0,22],[2,3],[3,3],[4,5],[5,5],[6,3],[7,3],[10,8],[21,2],[29,10],[37,4],[55,2],[60,5],[80,1],[94,4],[125,1],[145,2],[166,2],[175,2],[176,2],[179,6],[226,6]]],["7,11,13,14,15,19,35",29440,48,0,-52,[[0,8],[2,1],[3,1],[4,2],[5,2],[6,1],[7,1],[8,2],[11,2],[29,4],[43,2],[62,2],[102,2],[116,2],[146,2],[197,2]]],["7,11,13,14,15,19,35",31488,16,0,-170,[[0,32],[2,3],[3,5],[4,8],[5,8],[6,3],[7,5],[31,16],[49,16],[65,6],[66,4],[110,6],[117,6],[124,6],[125,4],[157,4],[166,2],[211,2],[215,2],[240,4],[265,2],[266,8],[291,2],[336,4],[350,10]]],["7,11,13,14,15,19,35",31488,48,0,-258,[[0,48],[2,5],[3,7],[4,12],[5,12],[6,5],[7,7],[8,6],[11,10],[30,24],[44,10],[48,4],[52,4],[64,2],[82,10],[83,2],[87,10],[120,4],[121,10],[136,4],[173,8],[202,8],[206,6],[253,4],[277,4]]],["7,11,13,14,15,19,35",31616,32,0,-72,[[0,18],[2,2],[3,3],[4,4],[5,4],[6,3],[7,2],[8,10],[33,8],[45,2],[73,6],[74,2],[86,2],[98,4],[99,2],[123,4],[151,4],[152,2],[153,4],[194,2],[274,4],[289,6],[340,2],[341,6],[424,2],[448,2]]],["7,11,13,14,15,19,35",31616,48,0,-32,[[0,8],[2,1],[3,1],[4,2],[5,2],[6,1],[7,1],[8,6],[9,2],[12,2],[16,2],[24,2],[32,4],[75,2],[115,2],[120,2],[155,2],[186,2],[244,2],[259,2]]],["7,11,13,14,15,19,35",31552,32,0,-40,[[0,8],[2,1],[3,1],[4,2],[5,2],[6,1],[7,1],[8,2],[15,4],[16,2],[32,4],[48,2],[88,2],[94,2],[121,2],[131,2],[164,2],[244,2],[259,2],[310,2]]],["7,11,13,14,15,19,35",31552,48,0,-107,[[0,22],[2,3],[3,3],[4,5],[5,5],[6,3],[7,3],[8,12],[11,4],[31,10],[65,2],[66,3],[85,1],[91,2],[92,1],[110,3],[118,4],[126,4],[158,4],[161,1],[211,2],[212,2],[215,6],[230,2],[281,6]]],["7,11,13,14,15,19,37",29440,48,0,-50,[[0,8],[2,1],[3,1],[4,2],[5,2],[6,1],[7,1],[8,2],[10,2],[28,4],[41,2],[76,2],[91,2],[120,2],[131,2],[171,2]]],["7,11,13,14,15,19,37",31488,48,0,-176,[[0,30],[2,4],[3,5],[4,6],[5,6],[6,4],[7,5],[8,14],[10,12],[29,12],[42,2],[46,2],[60,6],[62,2],[93,2],[95,4],[107,2],[125,2],[128,2],[137,2],[145,4],[175,2],[179,8],[190,2],[226,4],[228,4]]],["7,11,13,14,15,19,37",29504,48,0,-240,[[0,42],[2,6],[3,7],[4,8],[5,8],[6,7],[7,6],[8,26],[10,20],[14,4],[15,6],[29,16],[60,12],[87,4],[95,2],[107,2],[128,4],[137,4],[145,2],[146,2],[161,2],[165,2],[179,12],[197,2],[243,12]]],["7,11,13,14,15,19,37",31552,48,0,-106,[[0,20],[2,3],[3,3],[4,4],[5,4],[6,3],[7,3],[8,10],[10,10],[30,8],[44,2],[62,4],[63,2],[99,2],[111,2],[143,2],[151,2],[173,2],[185,4],[187,4],[202,4],[206,2],[253,4]]],["7,11,13,14,15,19,37",31360,48,0,-176,[[0,30],[2,4],[3,6],[4,5],[5,6],[6,4],[7,5],[8,16],[10,10],[29,12],[48,2],[60,4],[62,2],[64,2],[86,2],[93,4],[95,2],[106,2],[109,2],[126,2],[128,2],[133,2],[165,4],[179,8],[226,4],[228,6]]],["7,11,13,14,15,19,37",31616,48,0,-152,[[0,32],[2,4],[3,6],[4,6],[5,6],[6,5],[7,5],[8,14],[9,16],[11,18],[31,12],[46,2],[52,2],[54,2],[68,2],[80,2],[90,8],[118,2],[149,2],[157,2],[161,4],[164,2],[175,2],[188,2],[200,2],[213,8],[230,2],[234,6],[281,8]]],["7,11,13,14,15,19,49",29440,48,0,-52,[[0,8],[2,1],[3,1],[4,2],[5,2],[6,1],[7,1],[8,2],[11,2],[30,4],[43,2],[61,2],[103,2],[117,2],[157,2],[198,2]]],["7,11,13,14,15,19,49",29568,48,0,-258,[[0,48],[2,5],[3,7],[4,12],[5,12],[6,7],[7,5],[8,14],[11,2],[31,24],[41,4],[45,4],[53,2],[64,6],[74,8],[87,8],[88,2],[113,4],[114,10],[122,8],[143,6],[173,2],[207,12],[270,6],[347,4],[368,4]]],["7,11,13,14,15,19,49",31488,48,0,-276,[[0,48],[2,5],[3,7],[4,12],[5,12],[6,5],[7,7],[8,2],[11,14],[31,24],[44,8],[48,4],[53,10],[63,4],[83,10],[87,6],[94,4],[113,2],[120,4],[122,4],[136,4],[164,10],[202,12],[255,6]]],["7,11,13,14,15,19,49",31616,48,0,-95,[[0,24],[2,2],[3,4],[4,6],[5,6],[6,3],[7,3],[8,16],[9,2],[12,2],[33,12],[71,2],[75,6],[79,2],[94,4],[102,1],[106,3],[127,1],[136,2],[140,1],[146,2],[154,2],[156,6],[171,1],[180,2],[187,1],[200,2],[209,2],[245,6],[259,6],[278,1]]]];
const exceptions=[["7,11,13,14,15,19,35",29440,32,0],["7,11,13,14,15,19,35",31488,32,0]];

const nonkeys=q=>[q.holes.join(","),q.bits,q.singles,q.empty].join("/");
const certs=new Map(data.map(e=>[e.slice(0,4).join("/"),{rhs:e[4],z:e[5]}]));
const open=new Set(exceptions.map(e=>e.join("/")));
if(certs.size!==50||open.size!==2)throw Error("bad data");
const totals={closed:0,noLow:0,repair:0,weighted:0,survives:0,orbits:0,labelPair:0,orbitPair:0,checked:0,remaining:0};
for(const holes of reps){
 const {stats,survivors}=census(holes), orbits=representatives(holes,survivors);
 for(const k of ['closed','noLow','repair','weighted','survives'])totals[k]+=stats[k]??0;
 totals.orbits+=orbits.size;
 totals.labelPair+=survivors.filter(pairCut).length;
 for(const q of orbits.values()){
   if(pairCut(q)){totals.orbitPair++;continue;}
   const k=nonkeys(q),c=certs.get(k);
   if(c){verify(q,c);certs.delete(k);totals.checked++;}
   else if(open.delete(k))totals.remaining++;
   else throw Error("unaccounted orbit "+k);
 }
}
const want={closed:2221777,noLow:1739431,repair:396050,weighted:85568,survives:728,orbits:425,labelPair:594,orbitPair:373,checked:50,remaining:2};
if(certs.size||open.size||JSON.stringify(totals)!==JSON.stringify(want))throw Error(JSON.stringify(totals));
console.log(JSON.stringify({patterns:reps.length,...totals}));
console.log("Unresolved orbits: "+JSON.stringify(exceptions));
