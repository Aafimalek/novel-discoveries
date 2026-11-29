const forkSystem=(r,s,den=4,num=1)=>{
const n=1+r+s,a=n,qs=[];
function walk(i,j,L){if(i===r&&j===s){qs.push(L);return;}if(i<r)walk(i+1,j,[...L,1+i]);if(j<s)walk(i,j+1,[...L,1+r+j]);}walk(0,0,[0]);
const ranks=qs.map(o=>Array.from({length:n},(_,v)=>1+o.indexOf(v))),modes=ranks.flatMap(rank=>Array.from({length:n+1},(_,k)=>({rank,k:k+1})));
const total=3*den, width=modes.length+1, L=width-1;
const row=(u,v)=>modes.map(({rank,k})=>u===a?Math.min(rank[v],k):v===a?k-Math.min(rank[u],k):rank[u]<rank[v]?k:0);
const fix=[modes.map(m=>m.k),modes.map(m=>-m.k),modes.map(()=>1)].map(x=>[...x,0]);
const out=[];
for(const q of qs){
 if(r===s&&q[1]!==1)continue;
 for(let pos=1;pos<=n;pos++){
  const order=[...q.slice(0,pos),a,...q.slice(pos)];
  const pairs=[];for(let i=0;i<order.length;i++)for(let j=i+1;j<order.length;j++)pairs.push([order[i],order[j]]);
  const A=[...fix,...pairs.map(([u,v])=>[...row(u,v).map(c=>-c),1])],b=[total,-total,3*num,...pairs.map(()=>-2*den)],c=Array(width).fill(0);c[L]=1;
  out.push({order,A,b,c,pairs});
 }
}
return {out,qs,modes,rankValues:ranks};
};
function verifyLongerForks(data){
 const cases=[[2,3,60,56],[3,3,70,56]];
 for(let c=0;c<cases.length;c++){
  const [r,s,n,k]=cases[c],{out}=forkSystem(r,s,30,7);
  if(out.length!==n||data[c].length!==n)throw Error("coverage");
  let impossible=0;
  for(let i=0;i<n;i++){
   const {A,b}=out[i],[expected,raw]=data[c][i],seen=new Set();
   const w=raw.split(".").map(s=>s.split(":").map(t=>parseInt(t,36)));
   for(const [j,m] of w){
    if(!Number.isSafeInteger(j)||j<0||j>=b.length||!Number.isSafeInteger(m)||m<=0||seen.has(j))
     throw Error("invalid multiplier");
    seen.add(j);
   }
   const dot=f=>w.reduce((s,[j,m])=>s+BigInt(m)*BigInt(f(j)),0n);
   const rhs=dot(j=>b[j]);
   if(rhs!==BigInt(expected)||rhs>0n||A[0].some((_,k)=>dot(j=>A[j][k])<0n))throw Error("invalid bound");
   if(rhs===0n&&dot(j=>A[j].at(-1))<=0n)throw Error("missing slack bound");
   if(rhs<0n)impossible++;
  }
  if(impossible!==k)throw Error("classification count");
 }
 return 130;
}
function sharpnessControls(){
 const results=[];
 for(const [r,s,weak] of [[2,3,[[0,2,6],[0,4,5],[0,7,4],[9,5,6]]],
                           [3,3,[[0,2,9],[0,5,2],[0,8,4],[19,5,6]]]]){
  const {out,modes}=forkSystem(r,s,30,7),{A}=out[0],n=1+r+s;
  const weakWeights=Array(modes.length).fill(0);
  for(const [q,k,w] of weak)weakWeights[q*(n+1)+k-1]=w;
  const sum=weights=>weights.reduce((s,x,i)=>s+x*modes[i].k,0);
  const compare=weights=>A.slice(3).map(row=>-weights.reduce((s,x,i)=>s+x*row[i],0));
  const wTotal=sum(weakWeights),wCount=weakWeights.reduce((a,b)=>a+b,0);
  if(wTotal!==90||wCount!==21||compare(weakWeights).some(x=>3*x<2*wTotal))throw Error("weak control");
  const pure=Array(modes.length).fill(0);pure[1]=1;
  const counts=compare(pure);
  if(counts[0]!==1||counts.slice(1).some(x=>x!==2))throw Error("sharp perturbation");
  results.push([r,s,wTotal,wCount,out[0].order]);
 }
 return results;
}

const data=[[[0,"0:3.2:a.9:5.f:3"],[-30,"0:f.9:f.e:2.f:6"],[-60,"0:4.e:7"],[-270,"0:b.f:e.i:7"],[-300,"0:6.g:7.l:7"],[-1110,"0:b.h:e.n:l"],[0,"0:3.2:a.9:5.e:3"],[-30,"0:7.9:6.e:4.i:1"],[-30,"0:5.9:1.e:7"],[-120,"0:4.e:1.i:7"],[-300,"0:6.j:7.l:7"],[-1110,"0:b.k:e.n:l"],[0,"0:3.2:a.9:5.e:3"],[-30,"0:7.9:6.e:4.j:1"],[-30,"0:5.9:1.e:7"],[-120,"0:4.9:1.i:7"],[-300,"0:6.j:7.l:7"],[-1110,"0:b.m:e.n:l"],[0,"0:3.2:a.9:5.e:3"],[-30,"0:7.9:6.e:4.k:1"],[-30,"0:5.9:1.e:7"],[-120,"0:4.9:1.i:7"],[-210,"0:3.9:1.l:7"],[-1110,"0:b.m:l.n:e"],[-6,"0:1.2:4.9:2.e:1"],[-30,"0:j.9:f.e:a.j:4"],[-30,"0:5.9:1.e:7"],[-120,"0:4.9:1.i:7"],[-300,"0:6.j:7.l:7"],[-1110,"0:b.k:e.n:l"],[-6,"0:1.2:4.9:2.e:1"],[-30,"0:j.9:f.e:a.i:4"],[-30,"0:5.9:1.e:7"],[-120,"0:4.e:1.i:7"],[-300,"0:6.j:7.l:7"],[-1110,"0:b.m:e.n:l"],[-6,"0:1.2:4.9:2.e:1"],[-30,"0:j.9:f.e:a.i:4"],[-30,"0:5.9:1.e:7"],[-120,"0:4.e:1.i:7"],[-210,"0:3.e:1.l:7"],[-1110,"0:b.m:l.n:e"],[-6,"0:1.2:4.9:2.f:1"],[-30,"0:j.9:f.e:a.i:4"],[-60,"0:4.e:7"],[-270,"0:b.f:e.i:7"],[-300,"0:6.g:7.l:7"],[-1110,"0:b.m:e.n:l"],[-6,"0:1.2:4.9:2.f:1"],[-30,"0:j.9:f.e:a.i:4"],[-60,"0:4.e:7"],[-270,"0:b.f:e.i:7"],[-210,"0:3.i:1.l:7"],[-1110,"0:b.m:l.n:e"],[-6,"0:1.2:4.9:2.g:1"],[-30,"0:j.9:f.e:a.j:4"],[-60,"0:4.e:7"],[-150,"0:3.i:7"],[-690,"0:b.j:l.l:7"],[-1110,"0:b.k:l.n:e"]],[[0,"0:3.2:a.a:5.i:3"],[0,"0:4.a:3.g:2.m:1"],[-150,"0:j.g:j.l:3.m:9"],[-30,"0:1.l:2"],[-570,"0:f.m:o.p:8"],[-120,"0:2.n:3.s:2"],[-510,"0:5.o:8.u:8"],[0,"0:3.2:a.a:5.h:3"],[0,"0:4.a:3.g:2.l:1"],[-420,"0:14.g:14.l:o.p:3"],[-90,"0:7.h:8.l:4"],[-180,"0:4.l:1.p:8"],[-120,"0:2.q:3.s:2"],[-510,"0:5.r:8.u:8"],[0,"0:3.2:a.a:5.h:3"],[0,"0:4.a:3.g:2.l:1"],[-420,"0:14.g:14.l:o.q:3"],[-90,"0:7.h:8.l:4"],[-150,"0:5.b:1.g:1.p:8"],[-120,"0:2.q:2.s:3"],[-510,"0:5.t:8.u:8"],[0,"0:3.2:a.a:5.h:3"],[0,"0:4.a:3.g:2.l:1"],[-420,"0:14.g:14.l:o.r:3"],[-90,"0:7.h:8.l:4"],[-150,"0:5.b:1.g:1.p:8"],[-240,"0:4.b:1.g:1.s:8"],[-510,"0:5.t:8.u:8"],[0,"0:3.2:a.a:5.g:3"],[-30,"0:j.a:f.g:a.l:4"],[-60,"0:o.a:3.g:o.l:8.q:2"],[-90,"0:5.g:1.l:8"],[-180,"0:4.g:1.p:8"],[-120,"0:2.q:3.s:2"],[-510,"0:5.r:8.u:8"],[0,"0:3.2:a.a:5.g:3"],[-30,"0:j.a:f.g:a.l:4"],[-60,"0:o.a:3.g:o.l:8.p:2"],[-90,"0:5.g:1.l:8"],[-150,"0:5.a:1.l:1.p:8"],[-120,"0:2.q:2.s:3"],[-510,"0:5.t:8.u:8"],[0,"0:3.2:a.a:5.g:3"],[-30,"0:j.a:f.g:a.l:4"],[-60,"0:o.a:3.g:o.l:8.p:2"],[-90,"0:5.g:1.l:8"],[-150,"0:5.a:1.l:1.p:8"],[-240,"0:4.a:1.l:1.s:8"],[-510,"0:5.t:8.u:8"],[0,"0:3.2:a.a:5.g:3"],[-30,"0:j.a:f.g:a.m:4"],[-60,"0:o.a:3.g:o.l:8.p:2"],[-90,"0:5.a:1.l:8"],[-390,"0:d.a:2.m:g.p:8"],[-240,"0:4.h:1.l:1.s:8"],[-510,"0:5.t:8.u:8"],[0,"0:3.2:a.a:5.g:3"],[-30,"0:j.a:f.g:a.m:4"],[-60,"0:o.a:3.g:o.l:8.p:2"],[-90,"0:5.a:1.l:8"],[-390,"0:d.a:2.m:g.p:8"],[-240,"0:4.a:1.p:1.s:8"],[-510,"0:5.t:8.u:8"],[0,"0:3.2:a.a:5.g:3"],[-30,"0:j.a:f.g:a.n:4"],[-60,"0:o.a:3.g:o.l:8.q:2"],[-90,"0:5.a:1.l:8"],[-180,"0:4.a:1.p:8"],[-840,"0:e.a:3.q:o.s:8"],[-510,"0:5.r:8.u:8"]]];
console.log(JSON.stringify({verified:verifyLongerForks(data),sharpness:sharpnessControls()}));
