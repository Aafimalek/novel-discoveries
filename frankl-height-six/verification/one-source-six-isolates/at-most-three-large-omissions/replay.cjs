const orbitRepresentatives=(n)=>{
 const tris=Array.from({length:64},(_,x)=>x).filter(x=>x.toString(2).replaceAll("0","").length===3);
 const perms=(xs)=>xs.length===0?[[]]:xs.flatMap((v,i)=>perms(xs.filter((_,j)=>i!==j)).map(p=>[v,...p]));
 const pp=perms([0,1,2,3,4,5]),seen=new Set, reps=[];
 const key=xs=>[...xs].sort((a,b)=>a-b).join(",");
 const dfs=(start,chosen)=>{if(chosen.length<n){for(let i=start;i<tris.length;i++)dfs(i+1,[...chosen,tris[i]]);return;}if(seen.has(key(chosen)))return;reps.push(chosen);
 for(const p of pp)seen.add(key(chosen.map(x=>p.reduce((v,y,i)=>v|((x>>i&1)<<y),0))));
 };dfs(0,[]);return reps;
};
const census=(holes)=>{
 const pc=Array.from({length:64},(_,i)=>i.toString(2).replaceAll("0","").length);
 const one=[1,2,4,8,16,32],pair=pc.map((n,i)=>n===2?i:0).filter(Boolean);
 const js=pc.map((n,i)=>n>=4?i:0).filter(Boolean), stats={}, survivors=[];
 const add=k=>stats[k]=(stats[k]??0)+1;
 const arr=Array(64).fill(1);for(const hole of holes)arr[hole]=0;
 for(let bits=0;bits<1<<15;bits++){
  for(let i=0;i<15;i++)arr[pair[i]]=Boolean(bits&(1<<i));
  for(let singles=0;singles<64;singles++){
   if(pair.some(t=>(t&singles)===t&&!arr[t]))continue;
   for(const x of one)arr[x]=Boolean(x&singles);
   let closure=true;
   for(const hole of holes){
    const present=[];
    for(let u=hole;u>0;u=(u-1)&hole)if(arr[u])present.push(u);
    if(present.some(u=>present.some(v=>(u|v)===hole)))closure=false;
   }
   if(!closure)continue;
   const h=Array(64).fill(0);
   for(let t=63;t>=0;t--){
    for(const x of one)if(!(t&x))h[t]=Math.max(h[t],h[t|x]);
    if(t&&arr[t])h[t]++;
   }
   for(const empty of [0,1]){
    if(h[0]+empty>6)continue;arr[0]=empty;add("closed");
    let p=42-holes.length+empty+pc[singles],f=one.map(x=>26-holes.filter(hole=>hole&x).length+Number(Boolean(singles&x)));
    for(const t of pair)if(arr[t]){p++;for(let i=0;i<6;i++)if(t&one[i])f[i]++;}
    const margins=f.map(x=>p-2*x);
    if(!margins.some(x=>x>0)){add("noLow");continue;}
    if(margins.some((x,i)=>x>0&&margins.every((y,j)=>i===j||y<=-x))){add("repair");continue;}
    const safe=Array.from({length:64},(_,t)=>{
      for(let b=0;b<64;b++)if(arr[b]&&!arr[b|t])return false;
      return true;
    });
    let bad=false;
    for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){
      let u=0;for(let t=0;t<64;t++)if(safe[t]&&!(t&(one[i]|one[j])))u|=t;
      if(f[i]+f[j]-p>pc[u]&&(u?h[u]:h[0]+empty)>=4)bad=true;
    }
    if(bad){add("pair");continue;}
    for(const J of js){
      const j=pc[J];let A=0,E=0;
      for(let t=0;t<64;t++)if(safe[t]){
        const w=j-2*pc[t&J],z=t?h[t]:h[t]+empty;
        if(w>0&&z<6){if(z===5)A+=w;else if(z===4)E+=w;else E=99999;}
      }
      const D=margins.reduce((d,n,i)=>d+((one[i]&J)?n:0),0);
      if(E<=j&&7*(j-E)-A>D){bad=true;break;}
    }
    if(bad){add("weighted");continue;}
    add("survives");if(true)survivors.push({bits,singles,empty,p,margins});
   }
  }
 }
 return {stats,survivors};
};
const expected=[
 [[],603841,594079,9762,0,0],
 [[7],240856,231175,9081,600,0],
 [[7,56],95008,94828,180,0,0],
 [[7,25],97122,92268,4660,194,0],
 [[7,11],131384,119192,11176,1016,0],
 [[7,11,13],82996,70826,11150,1020,0],
 [[7,11,19],84592,66210,15574,2745,63],
 [[7,11,21],68210,58978,8668,564,0],
 [[7,11,28],52300,51762,462,76,0],
 [[7,11,49],53845,46860,6724,261,0],
 [[7,11,52],51912,51498,382,32,0],
 [[7,25,42],39636,39282,318,36,0]
];
const checkKey = x => JSON.stringify([...x].sort());
if(checkKey(expected.map(r=>r[0].join(",")))!==checkKey([0,1,2,3].flatMap(orbitRepresentatives).map(r=>r.join(",")))) throw Error("orbit coverage");
const censusResults = new Map();
for (const [holes,...expectedCounts] of expected) {
 const {stats,survivors}=census(holes); censusResults.set(holes.join(','),{survivors});
 const actual=["closed","noLow","repair","weighted","survives"].map(k=>stats[k]??0);
 if ((stats.pair??0)!==0 || JSON.stringify(actual)!==JSON.stringify(expectedCounts)) {
   throw Error(JSON.stringify({holes,stats}));
 }
}
console.log("Census counts verified.");

const matrix=q=>{
 const pc=x=>x.toString(2).replaceAll("0","").length,pair=Array.from({length:64},(_,x)=>x).filter(x=>pc(x)===2);
 const P=Array.from({length:64},(_,i)=>i).filter(n=>pc(n)>=3?![7,11,19].includes(n):n===0?q.empty:pc(n)===1?!!(q.singles&n):!!(q.bits&(1<<pair.indexOf(n))));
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
const normalize=qs=>{
const pc=x=>x.toString(2).replaceAll("0","").length,pair=Array.from({length:64},(_,x)=>x).filter(x=>pc(x)===2);
const perms=xs=>xs.length===0?[[]]:xs.flatMap((x,i)=>perms(xs.filter((_,j)=>j!==i)).map(r=>[x,...r]));
const sub=perms([2,3,4]).flatMap(r=>[[0,1,...r,5],[1,0,...r,5]]);
const key=({bits,singles,empty})=>bits*128+singles*2+empty;
const perm=(mask,p)=>p.reduce((out,y,i)=>out|((mask>>i&1)<<y),0);
const groups={};
for(const q of qs){
 const orbit=sub.map(p=>key({bits:pair.reduce((out,t,i)=>out|((q.bits>>i&1)<<pair.indexOf(perm(t,p))),0),singles:perm(q.singles,p),empty:q.empty}));
 const k=Math.min(...orbit);
 (groups[k]??=[]).push(q);
}
return Object.values(groups).map(g=>g.sort((a,b)=>key(a)-key(b)));
};
const certs=[{"bits":29472,"singles":12,"empty":0,"z":[[0,6],[2,1],[3,1],[4,1],[5,1],[6,2],[7,2],[8,2],[60,2],[68,2],[103,2],[127,2],[131,2],[153,2],[203,2],[256,2]],"rhs":-48},{"bits":29472,"singles":36,"empty":0,"z":[[0,7],[2,1],[3,1],[4,1],[5,2],[6,2],[7,1],[25,2],[42,2],[60,2],[70,1],[79,1],[108,2],[120,2],[222,1],[240,1],[242,1],[263,2],[311,2]],"rhs":-46},{"bits":29474,"singles":12,"empty":0,"z":[[0,7],[2,1],[3,1],[4,1],[5,1],[6,2],[7,2],[47,2],[58,2],[90,4],[108,2],[124,2],[157,4],[182,2],[230,2]],"rhs":-49},{"bits":29474,"singles":36,"empty":0,"z":[[0,7],[2,1],[3,1],[4,1],[5,2],[6,2],[7,1],[58,2],[62,2],[72,4],[100,1],[109,1],[137,2],[153,2],[250,1],[273,2],[341,4]],"rhs":-40},{"bits":29482,"singles":12,"empty":0,"z":[[0,14],[2,2],[3,2],[4,2],[5,2],[6,3],[7,3],[8,8],[11,2],[66,2],[81,2],[92,2],[96,2],[107,2],[118,2],[125,2],[153,4],[171,2],[186,2],[220,6],[224,2],[246,2],[268,4],[296,2],[349,2]],"rhs":-76},{"bits":29484,"singles":12,"empty":0,"z":[[0,21],[2,3],[3,3],[4,3],[5,3],[6,5],[7,5],[39,2],[49,6],[60,2],[75,2],[86,6],[121,10],[139,4],[154,4],[188,8],[195,4],[214,2],[236,6],[257,4]],"rhs":-131},{"bits":30496,"singles":36,"empty":0,"z":[[0,135],[2,19],[3,17],[4,17],[5,32],[6,32],[7,19],[43,59],[46,13],[73,27],[76,4],[82,3],[109,12],[111,26],[124,13],[134,25],[175,4],[229,4],[232,30],[250,7],[269,25],[323,3],[325,64],[386,4],[390,4],[440,30]],"rhs":-800},{"bits":30498,"singles":36,"empty":0,"z":[[0,38],[2,6],[3,5],[4,5],[5,8],[6,8],[7,6],[8,17],[28,2],[53,6],[62,2],[66,2],[83,6],[92,6],[96,4],[106,20],[125,3],[133,2],[136,4],[139,2],[145,2],[148,1],[162,10],[172,2],[190,4],[197,6],[206,2],[274,3],[315,4],[316,5],[332,8],[388,14]],"rhs":-173},{"bits":30500,"singles":36,"empty":0,"z":[[0,14],[2,2],[3,2],[4,2],[5,3],[6,3],[7,2],[51,1],[60,2],[64,4],[74,6],[77,2],[104,2],[116,2],[130,1],[131,2],[142,1],[165,4],[242,2],[260,2],[262,1],[300,2],[354,1],[356,6]],"rhs":-77},{"bits":32544,"singles":36,"empty":0,"z":[[0,31],[2,5],[3,4],[4,4],[5,7],[6,7],[7,5],[44,16],[47,2],[75,4],[88,4],[102,1],[103,4],[115,3],[116,2],[128,2],[138,2],[139,6],[181,2],[231,2],[238,4],[240,1],[280,8],[336,6],[339,14],[404,2],[408,2],[471,6]],"rhs":-162},{"bits":32546,"singles":36,"empty":0,"z":[[0,55],[2,10],[3,7],[4,7],[5,11],[6,11],[7,10],[8,17],[54,8],[64,6],[68,6],[85,12],[95,6],[99,4],[109,29],[129,5],[140,14],[167,8],[168,1],[171,6],[178,2],[180,2],[181,2],[193,2],[203,10],[204,8],[245,1],[246,5],[284,3],[306,6],[344,6],[345,14],[404,22]],"rhs":-226}];
const multiply = (a,b) => a.reduce((s,x,i)=>s+BigInt(x)*BigInt(b[i]),0n);
function verify(profile, cert) {
 const {n,A,b}=matrix(profile);
 const z=Array(b.length).fill(0);
 for(const [i,x] of cert.z){
   if(!Number.isInteger(i)||i<0||i>=b.length||!Number.isInteger(x)||x<=0||z[i])throw Error("bad multiplier");
   z[i]=x;
 }
 const rhs=multiply(z,b);
 if(rhs!==BigInt(cert.rhs)||rhs>=0n)throw Error("bad right-hand side");
 for(let j=0;j<n;j++)if(multiply(z,A.map(a=>a[j]))<0n)throw Error("bad coefficient");
}
function verifyAll(census) {
 const groups=normalize(census([7,11,19]).survivors);
 if(groups.length!==certs.length||groups.reduce((s,g)=>s+g.length,0)!==63)throw Error("unexpected orbit count");
 for(const [profile] of groups){
   const cert=certs.find(c=>c.bits===profile.bits&&c.singles===profile.singles&&c.empty===profile.empty);
   if(!cert)throw Error("missing representative");
   verify(profile,cert);
 }
 return groups.length;
}

console.log('Join certificates verified:',verifyAll(h=>censusResults.get(h.join(','))));
