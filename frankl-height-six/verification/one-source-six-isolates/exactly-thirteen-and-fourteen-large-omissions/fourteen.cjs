const graphCensus=(holes)=>{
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
const safeRules=pc.map((_,t)=>{
 const idx=x=>x===0?21:index.get(x);
 if(top.some((yes,r)=>yes&&!top[t|r]))return null;
 let no=0;const need=[];
 for(const r of [0,...low]){
  const u=t|r,i=idx(r);
  if(pc[u]>=3){if(!top[u])no|=1<<i;}
  else if(u!==r)need.push([1<<i,1<<idx(u)]);
 }
 return {no,need};
});
const Jset=pc.flatMap((n,i)=>n>=4?[i]:[]), stats={closed:0,noLow:0,repair:0,weighted:0,survives:0},survivors=[];
const neighbors=pair.map((_,i)=>bans.reduce((v,m)=>(m&63)===0&&((m>>6)&(1<<i))?v|((m>>6)^(1<<i)):v,0));
let bannedAll=0;for(const m of bans)if((m&63)===0&&(m>>6)!==0&&((m>>6)&((m>>6)-1))===0)bannedAll|=m>>6;
for(let singles=0;singles<64;singles++){
 let banned=bannedAll;
 for(const m of bans)if((m&63)!==0&&(m&singles&63)===(m&63)){
   if((m>>6)===0){banned=32768;break;}banned|=m>>6;
 }
 if(banned===32768)continue;
 const required=pairRequired[singles];
 for(let j=0;j<15;j++)if(required&(1<<j))banned|=neighbors[j];
 if(required&banned)continue;
 function visit(bits,avail,b,d,badEmptySingles){
  if(avail){
   const bit=avail&-avail, i=31-Math.clz32(bit), t=pair[i];avail^=bit;
   visit(bits,avail,b,d,badEmptySingles);
   for(let j=0;j<6;j++)if(t&one[j])d[j]++;
   visit(bits|bit,avail&~neighbors[i],b+1,d,badEmptySingles|(hi[t]===4?t:0));
   for(let j=0;j<6;j++)if(t&one[j])d[j]--;
   return;
  }
  const mask=(bits<<6)|singles;
  const n=b+pc[singles], m=one.map((x,i)=>n-2*(f0[i]+d[i]+Number(Boolean(singles&x))));
  const limit=Number(!(singles&badEmptySingles));
  for(let empty=0;empty<=limit;empty++){
   stats.closed++;
   const margins=m.map(x=>x+empty);
   if(margins.every(x=>x<=0)){stats.noLow++;continue;}
   if(margins.some((x,i)=>x>0&&margins.every((y,j)=>i===j||y<=-x))){stats.repair++;continue;}
   const all=mask|(empty<<21),h=hi.slice();
   for(let i=0;i<pair.length;i++)if(bits&(1<<i))h[pair[i]]++;
   for(const t of one){
     let high=0;for(const u of children[t])high=Math.max(high,h[u]);
     h[t]=high+Number(Boolean(singles&t));
   }
   h[0]=Math.max(...one.map(t=>h[t]))+empty;
   const S=[];
   for(let t=0;t<64;t++){
     const r=safeRules[t];if(!r||h[t]>=6||(r.no&all)||r.need.some(([a,b])=>(all&a)&&!(all&b)))continue;
     S.push(t);
   }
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
 const d=[0,0,0,0,0,0];let b=base,bad=0;
 for(let i=0;i<15;i++)if(required>>i&1){const t=pair[i];b++;if(hi[t]===4)bad|=t;for(let j=0;j<6;j++)if(t&one[j])d[j]++;}
 visit(required,32767&~(banned|required),b,d,bad);
}
return {stats,survivors};
};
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
 for(let k=0;k<=7;k++){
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

function fourteenHoleCensus(census) {
 const pc=x=>x.toString(2).replaceAll("0","").length;
 const ps=Array.from({length:64},(_,i)=>i).filter(i=>pc(i)===2);
 const perms=xs=>xs.length===0?[[]]:xs.flatMap((v,i)=>perms(xs.filter((_,j)=>i!==j)).map(p=>[v,...p]));
 const pp=perms([0,1,2,3,4,5]),perm=(t,p)=>p.reduce((m,x,i)=>m|((t>>i&1)<<x),0);
 const key=h=>[...h].sort((a,b)=>a-b).join(",");
 const holes=nineHoleReps(14), all=[],counts={},labels={},total={},types=[0,0,0,0,0,0,0,0];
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
 if(JSON.stringify(types)!=="[94,1049,4081,4535,1206,49,0,0]"||total.closed!==10769391||
    total.noLow!==6260650||total.repair!==2805113||total.weighted!==1701061||
    total.survives!==2567||counts.pair!==1985||counts.remaining!==4)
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



const finalCertificates=[["7,11,13,14,15,19,21,22,23,25,26,35,41,42",29184,32,0,-86,[[0,14],[2,2],[3,2],[4,3],[5,3],[6,3],[7,1],[8,4],[20,6],[22,6],[33,4],[54,2],[59,2],[65,2],[74,2],[79,8],[98,2],[133,6]]],["7,11,13,14,15,19,21,22,23,25,26,35,41,50",29184,32,0,-86,[[0,14],[2,2],[3,2],[4,3],[5,3],[6,3],[7,1],[8,4],[20,6],[23,6],[33,4],[54,2],[59,2],[65,2],[72,2],[79,8],[98,2],[133,6]]]];
function verifyFourteenHole(all){
 const key=q=>[q.holes.join(","),q.bits,q.singles,q.empty].join("/");
 const cert=new Map(finalCertificates.map(([holes,bits,singles,empty,rhs,data])=>[[holes,bits,singles,empty].join("/"),{rhs,data}]));
 if(all.length!==4||new Set(all.map(key)).size!==4)throw Error("bad survivor count");
 let arithmetic=0,structural=0;
 for(const q of all){
   const {A,b,S,h,marg}=eightHoleMatrix(q),k=key(q),c=cert.get(k);
   if(marg.some((v,i)=>v!==q.margins[i]))throw Error("bad margin");
   if(c){
     const seen=new Set();
     for(const [i,x] of c.data){
       if(!(Number.isInteger(i)&&0<=i&&i<b.length&&Number.isInteger(x)&&x>0)||seen.has(i))throw Error("bad multiplier");
       seen.add(i);
     }
     const dot=f=>c.data.reduce((s,[i,x])=>s+BigInt(x)*BigInt(f(i)),0n);
     if(dot(i=>b[i])!==BigInt(c.rhs)||c.rhs>=0||A[0].some((_,j)=>dot(i=>A[i][j])<0n))throw Error("bad certificate");
     arithmetic++;continue;
   }
   const m=marg[0],empty=S.filter(t=>!(t&28)),epsilon=Number(empty.length>0);
   const emptyTop=empty.reduce((s,t)=>s|t,0);
   if(m<2||marg[1]!==2-m||q.p<=m||marg.slice(2).some(v=>v>-m)||
      empty.some(t=>t&1)||(epsilon&&h[emptyTop]<5)||
      S.some(t=>(t&28)===4&&(t&3)===1)||
      h[36]<5||h[38]<4||-(marg[3]+marg[4])<=4+2*epsilon)
      throw Error("missing actual-set proof hypotheses");
   structural++;
 }
 if(arithmetic!==2||structural!==2)throw Error("incorrect split");
 return {arithmetic,structural};
}
const result=fourteenHoleCensus(graphCensus);
console.log(JSON.stringify({types:result.types,total:result.total,counts:result.counts,checked:verifyFourteenHole(result.all)}));
