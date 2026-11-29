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
   if(!Number.isInteger(i)||i<0||i>=b.length||!Number.isInteger(x)||x<=0||z[i])throw Error("bad multiplier");
   z[i]=x;
 }
 const rhs=multiply(z,b);
 if(rhs!==BigInt(cert.rhs)||rhs>=0n)throw Error("bad right-hand side");
 for(let j=0;j<n;j++)if(multiply(z,A.map(a=>a[j]))<0n)throw Error("bad coefficient");
}

const expected=[[[7,11,13,14],45984,43952,1552,480,0],[[7,11,13,19],52058,37148,13382,1524,4],[[7,11,13,22],38956,37495,1225,236,0],[[7,11,13,49],34657,24435,9939,283,0],[[7,11,13,50],33112,32152,872,88,0],[[7,11,19,28],33256,32360,848,48,0],[[7,11,19,35],58643,35647,16842,5746,408],[[7,11,19,37],43181,31646,10466,1065,4],[[7,11,19,44],33184,32288,864,32,0],[[7,11,21,25],46170,32733,12809,628,0],[[7,11,21,26],34580,33630,838,112,0],[[7,11,21,38],32604,31305,1119,180,0],[[7,11,21,41],36849,26569,9933,347,0],[[7,11,21,42],34440,33490,854,96,0],[[7,11,21,44],27698,26870,750,78,0],[[7,11,21,56],27120,26673,431,16,0],[[7,11,28,44],28753,27892,784,77,0],[[7,11,28,49],21706,21348,344,14,0],[[7,11,28,52],28348,27914,414,20,0],[[7,11,52,56],28018,28010,8,0,0],[[7,25,42,52],16386,16386,0,0,0],[[7,11,13,15],55620,35095,16429,4084,12]];
const certs=[{"profile":{"holes":[7,11,13,19],"bits":29472,"singles":12,"empty":0,"p":46,"margins":[2,0,-10,-10,-10,-12]},"status":0,"z":[[0,8],[2,1],[3,1],[4,1],[5,1],[6,2],[7,2],[58,4],[64,1],[74,1],[98,4],[123,1],[147,2],[171,2],[234,2]],"rhs":-71},{"profile":{"holes":[7,11,13,19],"bits":29488,"singles":12,"empty":0,"p":47,"margins":[3,-1,-9,-11,-9,-11]},"status":0,"z":[[0,8],[2,1],[3,1],[4,1],[5,1],[6,2],[7,2],[42,2],[53,2],[87,4],[93,1],[103,1],[127,4],[152,1],[176,2],[263,2]],"rhs":-65},{"profile":{"holes":[7,11,13,19],"bits":29492,"singles":12,"empty":0,"p":48,"margins":[4,-2,-10,-10,-8,-10]},"status":0,"z":[[0,40],[2,3],[3,7],[4,5],[5,5],[6,10],[7,10],[8,14],[11,2],[46,4],[49,2],[57,4],[60,2],[78,8],[89,8],[100,2],[103,6],[110,2],[114,6],[148,18],[154,3],[164,3],[188,18],[213,6],[217,4],[220,1],[237,6],[279,4],[336,1],[343,3]],"rhs":-249},{"profile":{"holes":[7,11,19,35],"bits":29440,"singles":48,"empty":0,"p":45,"margins":[1,1,-9,-9,-13,-13]},"status":0,"z":[[0,8],[2,1],[3,1],[4,2],[5,2],[6,1],[7,1],[8,2],[11,2],[31,4],[54,2],[66,2],[110,2],[119,2],[158,2],[297,2]],"rhs":-60},{"profile":{"holes":[7,11,19,35],"bits":29440,"singles":40,"empty":0,"p":45,"margins":[1,1,-9,-11,-11,-13]},"status":0,"z":[[0,8],[2,1],[3,1],[4,2],[5,1],[6,2],[7,1],[12,2],[25,4],[29,2],[39,2],[76,2],[137,2],[161,2],[242,2]],"rhs":-64},{"profile":{"holes":[7,11,19,35],"bits":31488,"singles":48,"empty":0,"p":46,"margins":[2,0,-8,-8,-12,-14]},"status":0,"z":[[0,48],[2,5],[3,7],[4,12],[5,12],[6,5],[7,7],[8,10],[11,6],[32,24],[52,4],[56,10],[67,6],[68,6],[88,2],[114,8],[115,2],[123,10],[130,4],[131,4],[164,8],[171,4],[259,4],[310,8],[311,6],[334,4]],"rhs":-306},{"profile":{"holes":[7,11,19,35],"bits":31488,"singles":40,"empty":0,"p":46,"margins":[2,0,-8,-10,-10,-14]},"status":0,"z":[[0,40],[2,5],[3,6],[4,9],[5,5],[6,9],[7,6],[12,20],[26,14],[30,2],[39,6],[53,5],[54,1],[65,8],[78,2],[88,1],[102,1],[142,2],[169,5],[180,2],[206,4],[253,12],[308,2],[326,8]],"rhs":-285},{"profile":{"holes":[7,11,19,35],"bits":31616,"singles":48,"empty":0,"p":47,"margins":[3,-1,-7,-7,-13,-13]},"status":0,"z":[[0,8],[2,1],[3,1],[4,2],[5,2],[6,1],[7,1],[8,6],[9,2],[12,2],[18,2],[26,2],[34,4],[89,2],[123,2],[128,2],[159,2],[200,2],[302,2],[371,2]],"rhs":-40},{"profile":{"holes":[7,11,19,35],"bits":31552,"singles":48,"empty":0,"p":47,"margins":[1,1,-7,-7,-13,-13]},"status":0,"z":[[0,22],[2,3],[3,3],[4,5],[5,5],[6,3],[7,3],[8,9],[11,7],[33,10],[58,3],[69,2],[70,3],[91,1],[97,2],[119,4],[128,4],[136,1],[149,2],[169,2],[193,1],[270,2],[271,5],[274,3],[289,2],[340,6]],"rhs":-125},{"profile":{"holes":[7,11,19,35],"bits":29456,"singles":40,"empty":0,"p":46,"margins":[2,0,-8,-12,-10,-12]},"status":0,"z":[[0,26],[2,4],[3,4],[4,5],[5,4],[6,5],[7,4],[13,14],[19,2],[26,6],[40,2],[41,4],[54,2],[65,6],[66,2],[98,2],[105,8],[164,2],[207,2],[217,2],[224,4],[269,4]],"rhs":-190},{"profile":{"holes":[7,11,19,35],"bits":31504,"singles":40,"empty":0,"p":47,"margins":[3,-1,-7,-11,-9,-13]},"status":0,"z":[[0,386],[2,59],[3,67],[4,67],[5,59],[6,73],[7,61],[8,224],[14,240],[24,44],[28,74],[48,12],[60,16],[70,12],[71,66],[76,4],[84,28],[85,12],[86,12],[96,80],[97,28],[107,10],[131,48],[138,86],[145,16],[212,12],[222,2],[259,34],[263,72],[310,48],[311,62],[365,4],[383,16]],"rhs":-2206},{"profile":{"holes":[7,11,19,35],"bits":31496,"singles":40,"empty":0,"p":47,"margins":[1,1,-7,-11,-9,-13]},"status":0,"z":[[0,126],[2,17],[3,18],[4,28],[5,17],[6,28],[7,18],[13,46],[27,42],[41,16],[42,20],[68,11],[73,1],[81,22],[101,14],[102,10],[109,34],[117,2],[170,2],[171,22],[197,20],[208,1],[234,14],[281,36],[336,2]],"rhs":-843},{"profile":{"holes":[7,11,19,35],"bits":29472,"singles":32,"empty":0,"p":45,"margins":[1,1,-11,-11,-11,-13]},"status":0,"z":[[0,6],[2,1],[3,1],[4,1],[5,1],[6,1],[7,1],[11,4],[14,2],[20,6],[30,2],[34,2],[47,4],[78,2],[99,2],[183,2],[387,2]],"rhs":-22},{"profile":{"holes":[7,11,19,35],"bits":29472,"singles":48,"empty":0,"p":46,"margins":[2,2,-10,-10,-12,-12]},"status":0,"z":[[0,8],[2,1],[3,1],[4,2],[5,2],[6,1],[7,1],[31,2],[38,2],[54,2],[65,1],[86,1],[91,1],[110,1],[119,2],[158,1],[179,1],[199,2],[297,2]],"rhs":-62},{"profile":{"holes":[7,11,19,35],"bits":31520,"singles":32,"empty":0,"p":46,"margins":[2,0,-10,-10,-10,-14]},"status":0,"z":[[0,6],[2,1],[3,1],[4,1],[5,1],[6,1],[7,1],[8,4],[9,4],[24,6],[29,2],[36,2],[107,2],[141,2],[168,4],[197,2],[256,2],[389,2]],"rhs":-16},{"profile":{"holes":[7,11,19,35],"bits":31520,"singles":16,"empty":0,"p":46,"margins":[2,0,-10,-10,-12,-12]},"status":0,"z":[[0,8],[2,1],[3,1],[4,2],[5,2],[6,1],[7,1],[24,6],[40,4],[92,2],[96,2],[193,2],[215,4],[270,2],[324,2],[409,2]],"rhs":-56},{"profile":{"holes":[7,11,19,35],"bits":31520,"singles":48,"empty":0,"p":47,"margins":[3,1,-9,-9,-11,-13]},"status":0,"z":[[0,8],[2,1],[3,1],[4,2],[5,2],[6,1],[7,1],[39,4],[68,2],[114,2],[164,2],[207,4],[259,2],[310,2],[379,2]],"rhs":-56},{"profile":{"holes":[7,11,19,35],"bits":31648,"singles":32,"empty":0,"p":47,"margins":[3,-1,-9,-9,-11,-13]},"status":0,"z":[[0,244],[2,35],[3,41],[4,46],[5,46],[6,41],[7,35],[18,24],[35,31],[49,138],[51,12],[54,12],[73,147],[92,5],[103,10],[104,44],[122,12],[126,6],[127,10],[131,48],[132,22],[173,5],[200,8],[207,16],[225,4],[239,95],[247,51],[255,61],[334,77],[337,46],[348,22],[352,5],[356,31],[403,36]],"rhs":-1320},{"profile":{"holes":[7,11,19,35],"bits":31648,"singles":48,"empty":0,"p":48,"margins":[4,0,-8,-8,-12,-12]},"status":0,"z":[[0,110],[2,16],[3,16],[4,23],[5,23],[6,16],[7,16],[8,66],[34,18],[45,12],[71,50],[89,14],[100,2],[101,30],[127,16],[128,2],[149,14],[159,14],[201,14],[230,14],[238,14],[246,28],[302,32],[324,18],[371,32]],"rhs":-600},{"profile":{"holes":[7,11,19,35],"bits":31584,"singles":32,"empty":0,"p":47,"margins":[1,1,-9,-9,-11,-13]},"status":0,"z":[[0,22],[2,3],[3,3],[4,5],[5,5],[6,3],[7,3],[17,12],[41,8],[60,4],[71,4],[95,2],[100,4],[122,2],[131,4],[176,2],[200,2],[223,10],[301,2],[302,6],[305,2],[316,4],[320,2],[371,6]],"rhs":-138},{"profile":{"holes":[7,11,19,35],"bits":31584,"singles":48,"empty":0,"p":48,"margins":[2,2,-8,-8,-12,-12]},"status":0,"z":[[0,22],[2,3],[3,3],[4,5],[5,5],[6,3],[7,3],[40,8],[50,2],[58,2],[69,4],[92,2],[97,4],[119,2],[128,2],[136,2],[169,2],[193,2],[215,10],[270,2],[271,4],[274,4],[289,4],[340,4]],"rhs":-138},{"profile":{"holes":[7,11,19,37],"bits":29472,"singles":36,"empty":0,"p":46,"margins":[2,0,-10,-10,-10,-12]},"status":0,"z":[[0,8],[2,1],[3,1],[4,1],[5,2],[6,2],[7,1],[25,2],[41,2],[58,2],[68,2],[102,2],[116,2],[233,2],[252,2],[298,2]],"rhs":-62},{"profile":{"holes":[7,11,19,37],"bits":29476,"singles":36,"empty":0,"p":47,"margins":[3,-1,-11,-9,-9,-11]},"status":0,"z":[[0,8],[2,1],[3,1],[4,1],[5,2],[6,2],[7,1],[56,2],[60,2],[70,4],[98,2],[131,2],[148,2],[243,2],[327,4]],"rhs":-56},{"profile":{"holes":[7,11,19,37],"bits":31520,"singles":36,"empty":0,"p":47,"margins":[3,-1,-9,-9,-9,-13]},"status":0,"z":[[0,8],[2,1],[3,1],[4,1],[5,2],[6,2],[7,1],[42,4],[82,2],[97,2],[130,2],[221,2],[259,2],[312,4],[410,2]],"rhs":-56},{"profile":{"holes":[7,11,19,37],"bits":31524,"singles":36,"empty":0,"p":48,"margins":[4,-2,-10,-8,-8,-12]},"status":0,"z":[[0,394],[2,45],[3,67],[4,50],[5,85],[6,85],[7,62],[8,92],[43,10],[49,10],[52,80],[60,34],[64,34],[81,28],[89,66],[93,66],[103,224],[131,36],[132,28],[134,34],[143,36],[154,13],[157,77],[184,46],[191,68],[206,21],[302,44],[306,10],[310,8],[320,68],[373,170],[445,2]],"rhs":-2157},{"profile":{"holes":[7,11,13,15],"bits":29472,"singles":12,"empty":0,"p":46,"margins":[2,0,-8,-8,-12,-12]},"status":0,"z":[[0,12],[4,1],[5,1],[6,5],[7,5],[38,2],[49,2],[60,4],[66,2],[67,2],[77,2],[78,2],[177,2]],"rhs":-142},{"profile":{"holes":[7,11,13,15],"bits":29488,"singles":12,"empty":0,"p":47,"margins":[3,-1,-7,-9,-11,-11]},"status":0,"z":[[0,64],[3,5],[4,2],[5,7],[6,25],[7,25],[40,10],[44,10],[51,10],[55,10],[68,4],[79,4],[90,38],[96,4],[97,4],[98,4],[100,6],[107,14],[108,4],[162,10],[250,4]],"rhs":-644},{"profile":{"holes":[7,11,13,15],"bits":29492,"singles":12,"empty":0,"p":48,"margins":[4,-2,-8,-8,-10,-10]},"status":0,"z":[[0,40],[3,5],[4,3],[5,2],[6,15],[7,15],[8,30],[10,10],[11,30],[74,6],[81,6],[85,6],[92,6],[103,4],[107,4],[114,4],[118,4],[159,6],[163,4],[170,6],[174,4],[221,4],[375,6]],"rhs":-310}];
const reps=[...orbitRepresentatives(4),[7,11,13,15]];
if(JSON.stringify(reps)!==JSON.stringify(expected.map(r=>r[0])))throw Error("pattern coverage");
const bitsize=x=>x.toString(2).replaceAll("0","").length;
const pair=Array.from({length:64},(_,x)=>x).filter(x=>bitsize(x)===2);
const perms=xs=>xs.length===0?[[]]:xs.flatMap((x,i)=>perms(xs.filter((_,j)=>j!==i)).map(r=>[x,...r]));
const pp=perms([0,1,2,3,4,5]);
const perm=(mask,p)=>p.reduce((out,y,i)=>out|((mask>>i&1)<<y),0);
const hkey=xs=>[...xs].sort((a,b)=>a-b).join(",");
const key=q=>q.bits*128+q.singles*2+q.empty;
let total=0,left=0,proved=0;
for(const [holes,...want] of expected){
 const {stats,survivors}=census(holes);
 const got=['closed','noLow','repair','weighted','survives'].map(k=>stats[k]??0);
 if(JSON.stringify(got)!==JSON.stringify(want))throw Error(JSON.stringify({holes,got,want}));
 const aut=pp.filter(p=>hkey(holes.map(t=>perm(t,p)))===hkey(holes));
 const orbitkey=q=>Math.min(...aut.map(p=>key({
  bits:pair.reduce((o,t,i)=>o|((q.bits>>i&1)<<pair.indexOf(perm(t,p))),0),
  singles:perm(q.singles,p),empty:q.empty})));
 const qs=new Map(survivors.map(q=>[key(q),q]));
 const groups=new Set(survivors.map(orbitkey));
 for(const c of certs.filter(c=>hkey(c.profile.holes)===hkey(holes))){
   const actual=qs.get(key(c.profile));
   if(!actual||c.status!==0||!groups.delete(orbitkey(actual)))throw Error("unexpected certificate profile");
   verify({holes,...actual},c);
   proved++;
 }
 if(groups.size)throw Error("missing certificates");
 total+=got[0];left+=survivors.length;
}
if(proved!==certs.length)throw Error("unused certificates");
console.log(JSON.stringify({patterns:reps.length,closed:total,survivors:left,proved}));
