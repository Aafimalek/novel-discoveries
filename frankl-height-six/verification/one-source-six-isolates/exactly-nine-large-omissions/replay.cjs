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
const nineHoleReps=(n)=>{
 const pc=x=>x.toString(2).replaceAll("0","").length, all=Array.from({length:64},(_,x)=>x),tris=all.filter(x=>pc(x)===3),four=all.filter(x=>pc(x)===4);
 const perms=xs=>xs.length===0?[[]]:xs.flatMap((x,i)=>perms(xs.filter((_,j)=>i!==j)).map(p=>[x,...p]));
 const perm=(t,p)=>p.reduce((o,x,i)=>o|((t>>i&1)<<x),0), maps=perms([0,1,2,3,4,5]).map(p=>all.map(t=>perm(t,p)));
 const key=s=>[...s].sort((a,b)=>a-b).join(",");
 const triplesIndex=new Map(tris.map((t,i)=>[t,i]));
 const out=[];
 function subsets(arr,start,count,chosen,f){
  if(count===0){f(chosen);return;}
  for(let i=start;i<=arr.length-count;i++)subsets(arr,i+1,count-1,[...chosen,arr[i]],f);
 }
 for(let k=0;k<=3;k++){
  const quadSeen=new Set();
  subsets(four,0,k,[],quads=>{
   const qk=key(quads);if(quadSeen.has(qk))return;
   for(const m of maps)quadSeen.add(key(quads.map(q=>m[q])));
   const subgroup=maps.filter(m=>key(quads.map(q=>m[q]))===qk);
   const seen=new Set();
   const needed=quads.map(q=>tris.filter(t=>(t&q)===t));
   function finish(i,forced){
    if(forced.length>n-k)return;
    if(i<needed.length){
     for(const omit of needed[i])finish(i+1,[...new Set([...forced,...needed[i].filter(t=>t!==omit)])]);
     return;
    }
    subsets(tris.filter(t=>!forced.includes(t)),0,n-k-forced.length,[],extra=>{
     const hs=[...forced,...extra],bitmask=hs.reduce((s,t)=>s|(1<<triplesIndex.get(t)),0);
     if(seen.has(bitmask))return;
     out.push([...hs,...quads].sort((a,b)=>a-b));
     for(const m of subgroup)seen.add(hs.reduce((s,t)=>s|(1<<triplesIndex.get(m[t])),0));
    });
   }
   finish(0,[]);
  });
 }
 return out;
};
const cutProfile=q=>{
 const pc=x=>x.toString(2).replaceAll("0","").length,one=[1,2,4,8,16,32];
 const pair=Array.from({length:64},(_,t)=>t).filter(t=>pc(t)===2);
 const P=Array.from({length:64},(_,t)=>t).filter(t=>pc(t)>=3?!q.holes.includes(t):t===0?q.empty:pc(t)===1?Boolean(q.singles&t):Boolean(q.bits&(1<<pair.indexOf(t))));
 const h=Array(64).fill(0);for(let t=63;t>=0;t--)h[t]=Number(P.includes(t))+Math.max(0,...one.filter(x=>!(x&t)).map(x=>h[t|x]));
 const safe=Array.from({length:64},(_,t)=>t).filter(t=>P.every(p=>P.includes(p|t)));
 for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){
   const forbidden=one[i]|one[j],u=safe.reduce((a,t)=>t&forbidden?a:a|t,0);
   if(h[u]>=4&&-(q.margins[i]+q.margins[j])>2*pc(u))return "pair";
 }
 const allowed=safe.filter(t=>h[t]<6);
 for(let i=0;i<6;i++)for(let j=0;j<6;j++){
   const a=q.margins[i],b=q.margins[j];
   const mode=a===1&&b===1?1:a>=2&&b===2-a&&q.p>a?2:0;if(i===j||!mode)continue;
   if(q.margins.some((m,k)=>k!==i&&k!==j&&m>-(mode===1?1:a)))continue;
   for(let k=0;k<6;k++){
     if(k===i||k===j)continue;
     const low=one[i]|one[j],z=one[k],X=low|z, H=one.filter(x=>!(x&X));
     const A=allowed.filter(t=>(t&X)===t);
     if(mode===1&&A.length)continue;
     if(mode===2&&A.length&&h[A.reduce((a,t)=>a|t,0)]<5)continue;
     if(H.some(t=>h[t|z]<5||h[t|z|one[i]]<4||h[t|z|one[j]]<4||(mode===2&&h[t|X]<3)))continue;
     const d=H.map(t=>-q.margins[one.indexOf(t)]).sort((x,y)=>x-y);
     if(mode===1&&d[0]+d[1]>4)return "three highs 1";
     if(mode===2&&d[0]+d[1]>8+2*Number(A.length>0))return "three highs 2";
   }
 }
 return null;
};

function nineHoleCensus(census) {
 const pc=x=>x.toString(2).replaceAll("0","").length;
 const ps=Array.from({length:64},(_,i)=>i).filter(i=>pc(i)===2);
 const perms=xs=>xs.length===0?[[]]:xs.flatMap((v,i)=>perms(xs.filter((_,j)=>i!==j)).map(p=>[v,...p]));
 const pp=perms([0,1,2,3,4,5]),perm=(t,p)=>p.reduce((m,x,i)=>m|((t>>i&1)<<x),0);
 const key=h=>[...h].sort((a,b)=>a-b).join(",");
 const holes=nineHoleReps(9), all=[],counts={},labels={},total={},types=[0,0,0,0];
 for(const hs of holes){
  types[hs.filter(t=>pc(t)===4).length]++;
  const r=census(hs);
  for(const [k,n] of Object.entries(r.stats))total[k]=(total[k]??0)+n;
  const aut=pp.filter(p=>key(hs.map(t=>perm(t,p)))===key(hs)),ids=new Set();
  for(const q of r.survivors){
   const result=cutProfile(q)??"remaining";
   labels[result]=(labels[result]??0)+1;
   const k=Math.min(...aut.map(p=>ps.reduce((o,t,i)=>o|((q.bits>>i&1)<<ps.indexOf(perm(t,p))),0)*128+perm(q.singles,p)*2+q.empty));
   if(ids.has(k))continue;
   ids.add(k);counts[result]=(counts[result]??0)+1;
   if(result==="remaining")all.push(q);
  }
 }
 if(JSON.stringify(types)!=="[312,485,107,2]"||total.closed!==4074713||total.noLow!==2976036||
    total.repair!==826063||total.weighted!==271047||total.survives!==1567||
    counts.pair!==1041||counts["three highs 2"]!==3||counts.remaining!==45)
   throw Error(JSON.stringify({types,total,counts,labels}));
 return {all,types,total,counts,labels};
}

const eightHoleMatrix=(profile)=>{
const pc=x=>x.toString(2).replaceAll("0","").length, ps=Array.from({length:64},(_,i)=>i).filter(i=>pc(i)===2),holes=profile.holes,bits=profile.bits,one=[1,2,4,8,16,32];
const P=Array.from({length:64},(_,i)=>i).filter(i=>pc(i)>=3?!holes.includes(i):pc(i)===2?Boolean(bits>>ps.indexOf(i)&1):i===0?Boolean(profile.empty):Boolean(i&profile.singles));
const h=Array(64).fill(0);for(let i=63;i>=0;i--)h[i]=Number(P.includes(i))+Math.max(0,...one.filter(x=>!(x&i)).map(x=>h[i|x]));
const S=Array.from({length:64},(_,i)=>i).filter(i=>h[i]<6&&P.every(t=>P.includes(t|i))),marg=one.map(x=>P.length-2*P.filter(t=>x&t).length);
const n=S.length+1,E=n-1,A=[],b=[],labels=[];
const add=(terms,k,label)=>{const r=Array(n).fill(0);for(const [i,a] of terms){if(i<0)throw Error("bad index");r[i]+=a;}A.push(r);b.push(k);labels.push(label);};
const slice=(t)=>S.indexOf(t), sel=(fn,c=1)=>S.flatMap((t,i)=>fn(t)?[[i,c]]:[]);
add([[slice(63),-1],[E,1]],-7,"full");
add(sel(()=>true,-1),-P.length,"size");
for(let i=0;i<6;i++){
 const x=one[i],r=S.map((t,j)=>[j,t&x?1:-1]);add(r,marg[i],"freq "+i);

}
S.forEach((t,j)=>{if(h[t]===4)add([[j,1],[E,-1]],7,"cap "+t);if(h[t]===5)add([[j,1]],1,"cap "+t);});
S.forEach((t,i)=>S.forEach((u,j)=>{if(i>=j||h[t]<4||h[u]<4)return;const v=t|u;if(h[t]===5&&h[u]===5)add([[i,1],[j,1],[slice(v),-1]],1,"join "+t+","+u);else add([[i,1],[j,1],[slice(v),-1],[E,-1]],7,"join "+t+","+u);}));
return {n,A,b,S,h,labels,add,sel,E,slice,pc,marg};
};
function verifyNineHole(all,packed){
 const key=q=>[q.holes.join(","),q.bits,q.singles,q.empty].join("/");
 const cert=new Map(packed.map(([holes,bits,singles,empty,rhs,data])=>[[holes,bits,singles,empty].join("/"),{rhs,data}]));
 if(cert.size!==45||packed.length!==45||all.length!==45)throw Error("bad certificate count");
 for(const q of all){
  const k=key(q),c=cert.get(k);
  if(!c)throw Error("missing certificate");
  const {A,b}=eightHoleMatrix(q),pairs=c.data.split(".").map(s=>s.split(":").map(t=>parseInt(t,36))),seen=new Set();
  for(const [i,x] of pairs){
    if(!(Number.isSafeInteger(i)&&0<=i&&i<b.length&&Number.isSafeInteger(x)&&x>0)||seen.has(i))throw Error("bad multiplier");
    seen.add(i);
  }
  const dot=f=>pairs.reduce((acc,[i,x])=>acc+BigInt(x)*BigInt(f(i)),0n);
  const rhs=dot(i=>b[i]);
  if(rhs>=0n||rhs!==BigInt(c.rhs)||A[0].some((_,j)=>dot(i=>A[i][j])<0n))throw Error("bad certificate");
  cert.delete(k);
 }
 if(cert.size)throw Error("leftover certificate");
 return all.length;
}


const packed=[["7,11,13,14,19,21,35,37,50",29440,48,0,-72,"0:8.2:1.3:1.4:2.5:2.6:1.7:1.8:2.a:2.q:4.11:2.1g:2.28:2.3e:2.44:2"],["7,11,13,14,15,19,21,22,35",29440,16,0,-97,"0:i.2:2.3:3.4:4.5:4.6:1.7:4.8:4.d:2.e:6.s:8.1c:6.1t:a.2h:4.2r:2.3b:4.3l:2.49:6.4o:2.50:1.53:3.5j:1"],["7,11,13,14,15,19,21,26,35",29440,16,0,-776,"0:40.2:n.3:h.4:w.5:w.6:8.7:w.8:w.d:g.f:1c.s:1s.1c:1c.1m:8.1v:g.24:i.25:4.2f:28.3c:q.3l:g.49:1c.4n:u.55:g.5j:i"],["7,11,13,14,15,19,21,35,37",19072,48,0,-63,"0:8.2:1.3:2.4:1.5:2.6:1.7:1.8:2.d:2.j:2.o:4.z:2.1f:1.1s:1.2c:2.37:1"],["7,11,13,14,15,19,21,35,37",19328,48,0,-90,"0:c.2:1.3:3.4:2.5:3.6:2.7:1.8:2.p:6.11:4.1r:2.2e:2.2g:2.3d:2.3h:2.42:4"],["7,11,13,14,15,19,21,35,37",23168,48,0,-147,"0:k.2:2.3:5.4:3.5:5.6:2.7:3.8:4.p:a.10:4.15:2.1h:1.1l:2.1v:1.2e:2.2g:4.3d:3.3n:6.4f:4"],["7,11,13,14,15,19,21,35,37",23424,48,0,-454,"0:20.2:6.3:f.4:f.5:f.6:b.7:a.8:e.9:k.r:u.w:6.12:a.14:a.19:2.1q:a.1u:6.25:i.36:c.3l:6.3p:6.3x:8.43:4.4i:k.4x:a.5q:6"],["7,11,13,14,15,19,21,35,37",25216,48,0,-78,"0:a.2:1.3:2.4:2.5:3.6:1.7:1.9:2.f:2.o:6.19:2.1g:2.2a:2.3h:2.6k:2"],["7,11,13,14,15,19,21,35,37",25472,48,0,-744,"0:2s.2:9.3:l.4:k.5:t.6:c.7:9.9:e.p:1m.1b:i.1i:6.1j:m.2e:c.2f:4.2g:8.3d:2.3j:i.3o:a.43:e.6k:6.73:2.76:a"],["7,11,13,14,15,19,21,35,37",26240,48,0,-246,"0:y.2:5.3:7.4:5.5:7.6:5.7:5.9:g.p:e.v:a.1i:4.2i:4.2y:2.3d:4.3f:2.3m:4.3o:a.4f:a"],["7,11,13,14,15,19,21,35,37",26496,48,0,-964,"0:3y.2:k.3:n.4:s.5:s.6:n.7:k.9:1s.q:1k.w:14.1k:6.1l:g.23:6.2m:g.2x:6.31:8.32:a.3j:8.3t:8.3v:10.49:e.4b:a.52:14"],["7,11,13,14,15,19,21,35,37",27264,16,0,-238,"0:12.2:3.3:8.4:8.5:8.6:3.7:8.8:c.a:8.e:6.g:a.k:8.s:g.1c:a.1m:4.1s:2.2h:e.34:6.3b:6.3j:6.42:2.4e:4.4r:a.5l:6"],["7,11,13,14,15,19,21,35,37",27264,48,0,-59,"0:8.2:1.3:2.4:1.5:2.6:1.7:1.8:2.a:2.q:4.12:2.1k:1.1y:1.2b:2.33:2.40:1.4b:2"],["7,11,13,14,15,19,21,35,37",27392,48,0,-74,"0:a.2:1.3:2.4:2.5:3.6:1.7:1.p:6.1b:2.1i:2.1o:2.2e:2.3o:2.4f:2.76:2"],["7,11,13,14,15,19,21,35,37",27520,16,0,-63,"0:c.2:1.3:2.4:3.5:3.6:1.7:2.8:4.f:4.u:6.1c:2.1g:2.1x:2.22:2.25:2.2m:1.2y:1.3c:6.40:1.47:1.48:2.4s:2.5q:2.65:2.68:2.72:2.7i:1"],["7,11,13,14,15,19,21,35,37",27520,32,0,-1738,"0:6w.2:l.3:1n.4:18.5:1n.6:18.7:l.e:1e.s:3a.12:i.14:10.16:24.1m:4.20:12.2b:2k.2d:8.2j:u.2u:c.3b:16.3d:u.4a:8.4e:y.58:1o.5o:s.6f:1m"],["7,11,13,14,15,19,21,35,37",27520,48,0,-244,"0:10.2:3.3:9.4:6.5:9.6:5.7:4.8:6.a:4.r:i.12:4.14:8.1r:2.1x:4.28:2.29:4.2f:8.36:6.38:6.47:6.4j:6.4x:2.4z:4"],["7,11,13,14,15,19,21,35,37",31616,16,0,-6140,"0:sw.2:2j.3:63.4:5u.5:65.6:3d.7:4y.8:3i.9:5a.b:1u.u:ca.16:1o.1c:1a.1e:4u.1g:5g.1x:1s.21:58.25:4y.2f:52.35:2a.3c:ci.3p:m.3q:4.47:52.48:4.49:m.4o:1o.4s:26.50:4u.5o:7q.68:8u.72:84"],["7,11,13,14,15,19,21,35,37",31616,48,0,-892,"0:4g.2:e.3:y.4:w.5:y.6:n.7:n.8:y.9:1s.b:1u.t:1w.17:i.1c:i.1e:m.1s:i.1v:e.2c:s.31:4.32:4.39:i.3k:4.41:s.43:4.4a:8.4l:c.4t:a.50:i.5h:o.5v:1a.6r:e"],["7,11,13,14,15,19,21,35,38",29440,16,0,-192,"0:w.2:5.3:5.4:6.5:6.6:4.7:6.8:g.9:k.d:8.f:4.j:k.r:c.1a:4.26:2.2b:2.2e:2.2m:2.2n:2.2q:2.2y:8.3b:2.3d:2.42:4.4x:8"],["7,11,13,14,15,19,21,35,38",29568,16,0,-446,"0:28.2:c.3:d.4:f.5:f.6:a.7:f.8:14.9:4.g:u.k:4.s:u.1c:a.1v:1a.29:4.2c:4.2f:4.2i:4.2q:6.2r:4.2u:6.2z:6.33:c.3n:a.47:k.49:q.4r:u"],["7,11,13,14,15,19,21,35,42",29440,16,0,-38,"0:6.2:1.3:1.4:1.5:1.6:1.7:1.8:4.a:4.f:2.j:4.l:2.r:2.1k:2.3h:2.43:2"],["7,11,13,14,15,19,21,35,42",29568,16,0,-36,"0:6.2:1.3:1.4:1.5:1.6:1.7:1.8:4.a:2.g:2.k:2.s:2.1m:2.2h:2.3n:2.47:2.4a:2.4s:2"],["7,11,13,14,15,19,21,35,49",29440,32,0,-1384,"0:6i.2:j.3:1a.4:1g.5:1g.6:1g.7:d.8:1g.m:q.p:26.t:2w.16:26.21:12.2b:3m.2v:c.2x:k.35:o.36:c.39:c.3c:c.3p:o.3s:e.4b:e.57:i.5p:q.6f:26"],["7,11,13,14,15,19,21,35,49",31488,32,0,-218,"0:16.2:4.3:a.4:7.5:a.6:7.7:4.9:a.b:6.o:e.v:k.17:4.19:c.1h:6.1u:c.1y:6.2h:4.2s:4.35:g.41:8.49:6.4b:2.4x:2.6a:6.6m:e.6q:8.7i:6"],["7,11,13,14,15,19,21,35,50",21248,48,0,-72,"0:8.2:1.3:1.4:2.5:2.6:1.7:1.8:2.d:2.j:2.p:4.z:2.1d:2.2s:2"],["7,11,13,14,15,19,21,35,50",22272,48,0,-66,"0:8.2:1.3:1.4:2.5:2.6:1.7:1.8:2.q:4.10:2.1f:2.2x:2.3m:2.4f:2.4g:2"],["7,11,13,14,15,19,21,35,50",25344,48,0,-72,"0:8.2:1.3:1.4:2.5:2.6:1.7:1.9:2.f:2.p:4.v:2.1g:2.2b:2.3i:2"],["7,11,13,14,15,19,21,35,50",26368,48,0,-66,"0:8.2:1.3:1.4:2.5:2.6:1.7:1.9:2.q:4.v:2.1i:2.2x:2.3m:2.3p:2.4f:2"],["7,11,13,14,15,19,21,35,50",28928,48,0,-72,"0:8.2:1.3:1.4:2.5:2.6:1.7:1.8:2.d:2.i:2.p:4.15:2.1e:2.2b:2"],["7,11,13,14,15,19,21,35,50",29184,48,0,-72,"0:8.2:1.3:1.4:2.5:2.6:1.7:1.9:2.l:2.p:4.v:2.1l:2.2b:2.3t:2"],["7,11,13,14,15,19,21,35,50",29248,48,0,-66,"0:8.2:1.3:1.4:2.5:2.6:1.7:1.9:2.q:4.v:2.1o:2.2x:2.3m:2.3p:2.4f:2"],["7,11,13,14,15,19,21,35,50",29440,16,0,-97,"0:i.2:3.3:2.4:4.5:4.6:1.7:4.8:4.e:2.g:6.t:8.1d:6.1o:1.1s:2.1t:3.2h:a.2x:3.30:1.3n:4.3w:2.40:1.4s:6.5m:2"],["7,11,13,14,15,19,21,35,50",29440,32,0,-288,"0:1c.2:7.3:8.4:9.5:9.6:9.7:6.8:o.a:u.e:u.l:c.o:6.s:i.14:6.1k:e.2r:2.3a:4.3k:2.3m:4.3q:4.41:4.45:2.50:c.5q:6"],["7,11,13,14,15,19,21,35,50",29440,48,0,-68,"0:8.2:1.3:1.4:2.5:2.6:1.7:1.8:2.a:2.r:4.12:2.1j:2.2b:2.32:2.4c:2"],["7,11,13,14,15,19,21,35,50",29952,48,0,-160,"0:k.2:3.3:2.4:5.5:5.6:2.7:3.8:2.j:4.q:a.13:2.17:6.1g:4.1l:2.2f:4.2k:2.3l:6"],["7,11,13,14,15,19,21,35,50",30208,48,0,-110,"0:e.2:2.3:2.4:3.5:4.6:1.7:2.9:2.q:8.1c:4.1o:4.21:2.2y:2.40:4.5i:2"],["7,11,13,14,15,19,21,35,50",30272,48,0,-450,"0:24.2:e.3:7.4:h.5:l.6:7.7:a.8:10.s:16.13:6.18:6.1k:6.1r:6.22:e.23:2.28:2.2e:e.2f:i.3c:a.3k:4.3r:6.4h:i.4k:e.4z:4.5b:e"],["7,11,13,14,15,19,21,35,50",30464,16,0,-236,"0:w.2:5.3:3.4:8.5:8.6:3.7:5.k:8.t:g.18:2.19:4.1d:a.1m:2.1n:4.1t:4.2h:c.2i:4.2x:4.3w:6.4o:2.4s:8.5l:2.5m:8"],["7,11,13,14,15,19,21,35,50",30464,32,0,-266,"0:1c.2:7.3:8.4:9.5:9.6:9.7:6.8:4.a:m.e:2.m:i.t:i.12:q.1m:e.2b:2.2c:6.2v:2.3f:4.3q:2.3s:4.3w:4.48:4.4c:2.55:e.59:i.60:e"],["7,11,13,14,15,19,21,35,50",30464,48,0,-356,"0:1c.2:7.3:5.4:c.5:c.6:5.7:7.8:6.a:a.s:o.13:a.17:4.1b:4.1k:6.1l:4.1r:4.2e:4.2f:a.2t:4.3q:a.4g:8.4k:6.5b:4"],["7,11,13,14,15,19,21,35,52",27264,48,0,-59,"0:8.2:1.3:2.4:1.5:2.6:1.7:1.8:2.a:2.r:4.12:2.1i:1.1s:1.2b:2.2v:1.41:2.4c:2"],["7,11,13,14,15,19,35,49,50",29440,16,0,-194,"0:10.2:5.3:5.4:8.5:8.6:2.7:8.8:8.f:4.i:c.u:g.1e:c.1s:2.1u:6.1v:2.29:6.2b:4.34:k.3m:4.41:6.42:4.5a:c.6g:4"],["7,11,13,14,15,19,35,49,50",29440,48,0,-70,"0:8.2:1.3:1.4:2.5:2.6:1.7:1.8:2.b:2.t:4.15:2.1m:2.26:2.30:2.51:2"],["7,11,13,14,15,19,37,49,50",29440,48,0,-68,"0:8.2:1.3:1.4:2.5:2.6:1.7:1.8:2.a:2.s:4.13:2.1i:2.2d:2.3d:2.4d:2"]];
const result=nineHoleCensus(census);
console.log(JSON.stringify({types:result.types,total:result.total,counts:result.counts,labels:result.labels,checked:verifyNineHole(result.all,packed)}));
