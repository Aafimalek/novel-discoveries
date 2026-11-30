// Run with Node.js. Safely replays a finite counting argument with exact integer masks.

const pop=n=>{let c=0;for(;n;n &=n-1)c++;return c};
const rank=k=>Array.from({length:256},(_,i)=>i).filter(x=>pop(x)===k);
const triples=rank(3), fours=rank(4), fives=rank(5);
const shadows=triples.map(x=>fours.reduce((a,y,i)=>(x&y)===x?a|(1n<<BigInt(i)):a,0n));
const bit=fours.map((_,i)=>1n<<BigInt(i));
const incident=fours.map(x=>triples.flatMap((y,i)=>(x&y)===y?[i]:[]));
const bitCount=n=>{let c=0;for(;n;n&=n-1n)c++;return c};
// At least one chosen triple can be relabeled to the smallest bit mask.
function bases(t,a){
 const result=new Set();
 function visit(start, left, mask){
  if(!left){result.add(mask);return;}
  for(let j=start;j<=shadows.length-left;j++){
    const z=mask|shadows[j];
    if(bitCount(z)<=a)visit(j+1,left-1,z);
  }
 }
 visit(1,t-1,shadows[0]);return result;
}
// Track triple degrees incrementally as extra rank-four holes are added.
function enumerate(t,a,d,collect){
 const found=new Set(), start=representatives(t,a);
 let max=0,candidates=0,seen=0;
 for (const base of start){
 const chosen=[],extra=[],degree=Array(56).fill(0);
 for(let i=0;i<fours.length;i++){
   if(base&bit[i]){chosen.push(i);for(const j of incident[i])degree[j]++;}
   else extra.push(i);
 }
 const hist=Array(6).fill(0);for(const n of degree)hist[n]++;
 function explore(first,left,mask){
  let sum=0, remaining=d;
  for(let k=5;k>0&&remaining;k--){const use=Math.min(remaining,hist[k]);sum+=k*use;remaining-=use;}
  // One further four contributes four total degrees. Prune only below both thresholds.
  if(sum+4*left<3*a)return;
  if(!left){
   max=Math.max(max,sum);seen++;
   if(sum>=3*a){candidates++;if(collect)found.add(mask);}
   return;
  }
  for(let j=first;j<=extra.length-left;j++){
   const i=extra[j];
   for(const z of incident[i]){hist[degree[z]]--;degree[z]++;hist[degree[z]]++;}
   explore(j+1,left-1,mask|bit[i]);
   for(const z of incident[i]){hist[degree[z]]--;degree[z]--;hist[degree[z]]++;}
  }
 }
 explore(0,a-chosen.length,base);
 }
 return {t,a,d,max,base:start.size,seen,candidates,found:[...found].map(x=>x.toString())};
}
function tasks(budget, cap=[0,5,9,12,14,15]){
 let C={};
 for(let a=15;a<=budget;a++)if(a+Math.ceil(3*a/5)<=budget)C['5,'+a]=budget-a;
 for(let c=0;c<=1;c++)for(let t=0;t<5;t++)for(let a=Math.max(cap[t],10*c);a<=budget;a++)for(let b=5*c;b<=a;b++)for(let d=Math.max(Math.ceil(3*a/5),10*c);d<=budget-a-b-c;d++)for(let e=0;e<=Math.min(t,d);e++)if(40-8*e-2*b-4*c-2*(t-e)<=0)C[t+','+a]=Math.max(C[t+','+a]??0,d);
 return Object.entries(C).map(([key,d])=>[...key.split(',').map(Number),d]);
}

function permutations(values) {
 if (!values.length)return [[]];
 return values.flatMap((v,i)=>permutations(values.filter((_,j)=>i!==j)).map(p=>[v,...p]));
}
const fourIndex=new Map(fours.map((x,i)=>[x,i]));
const table=permutations([0,1,2]).flatMap(p=>permutations([3,4,5,6,7]).map(q=>{
 const order=p.concat(q);
 return fours.map(x=>{let v=0;for(let j=0;j<8;j++)if(x&(1<<j))v|=1<<order[j];return bit[fourIndex.get(v)];});
}));
// The 3!·5! permutations fixing the designated triple preserve all tests.
function representatives(t,a){const src=bases(t,a),out=new Set();
 while (src.size){const start=src.values().next().value;
 out.add(start); const indexes=fours.flatMap((_,i)=>start&bit[i]?[i]:[]);
 for(const map of table){let dest=0n;for(const i of indexes)dest|=map[i];src.delete(dest);}
 }return out;}



const budget = process.argv[2] === undefined ? 40 : Number(process.argv[2]);
const group = process.argv[3];
if (process.argv.length > 4 || ![40, 41, 42].includes(budget) ||
    (group !== undefined && group !== '--list-groups' && (budget === 40 || !/^\d+,\d+$/.test(group)))) {
 throw new Error('usage: node enumerate-forty.cjs [40|41|42 [T,A|--list-groups]]');
}
if (group === '--list-groups') {
 console.log(JSON.stringify(tasks(budget)));
 process.exit(0);
}
const groups = tasks(budget).filter(([t,a]) => group === undefined || group === t+','+a);
if (!groups.length) throw new Error('no groups match the requested exceptional-triple and four counts');
const results=[];
const pairs=rank(2);
for(const [t,a,d] of groups){
 if (budget >= 41) console.error(JSON.stringify({phase:"begin",t,a,d}));
 const r=enumerate(t,a,d,true);
 
 const surviving=new Set();
 let stars=0, exactTs=0, scored=0;
 for(const raw of r.found) {
  const mask=BigInt(raw);
  const missing=fours.filter((_,i)=> mask&bit[i]);
  if(pairs.some(q=>missing.filter(f=>(q&f)===q).length===15)){stars++;continue;}
  const exactT=shadows.filter(z=>(z&mask)===z).length;
  if(t<5&&exactT!==t){exactTs++;continue;}
  const deg=triples.map(x=>missing.filter(y=>(x&y)===x).length).sort((a,b)=>b-a);
  let inc=0,min=0;while(inc<3*a)inc+=deg[min++];
  const maxF=fives.filter(x=>missing.filter(y=>(x&y)===y).length>=4).length;
  const counts=[];
  if(t===5)counts.push([min,maxF,exactT]);
  else
   for(let h=min;h<=d;h++)for(let c=0;c<=1;c++)for(let b=5*c;b<=Math.min(a,maxF,budget-a-h-c);b++)for(let e=0;e<=Math.min(t,h);e++){
    if((!c||a>=10&&h>=10)&&40-8*e-2*b-4*c-2*(t-e)<=0)counts.push([h,b,c,e]);
   }
  if(counts.length)surviving.add(JSON.stringify({raw,counts}));
  else scored++;
 }
 const z={t,a,d,found:r.found.length,stars,exactTs,scored,surviving:[...surviving]};
 results.push(z);
 if (budget >= 41) console.error(JSON.stringify({phase:"end",t,a,d,
   found:z.found,stars:z.stars,exactTs:z.exactTs,scored:z.scored,surviving:z.surviving.length}));
}

function scoreResidual(results,budget){
 let all=0, lower=Infinity;
 const open=[];
 for(const r of results){
  const {t,a}=r;
  for(const item of r.surviving){
   const {raw,counts}=JSON.parse(item),mask=BigInt(raw);
   const missing=fours.filter((_,i)=>mask&bit[i]);
   const exceptional=triples.filter((_,i)=>(shadows[i]&mask)===shadows[i]);
   const possibleFives=fives.filter(x=>missing.filter(y=>(x&y)===y).length>=4);
   let scenarios=counts;
   if(t===5){
    const [min,maxF]=counts[0];
    scenarios=[];
    for(let c=0;c<=1;c++)for(let b=5*c;b<=Math.min(maxF,budget-a-Math.max(min,10*c)-c);b++)if(!c||a>=10)scenarios.push([Math.max(min,10*c),b,c]);
   }
   for(const [d,b,c,e] of scenarios){
    const eligible=(x,y)=>{
     const u=x|y;
     return pop(u)===4&&(b<4||possibleFives.filter(f=>(u&f)===u).length<4);
    };
    let alpha=0;
    for(let i=0;i<1<<exceptional.length;i++){
     const q=exceptional.filter((_,j)=>(i>>j)&1);
     if(q.every((x,j)=>q.slice(j+1).every(y=>!eligible(x,y))))alpha=Math.max(alpha,q.length);
    }
    if(e!==undefined)alpha=Math.min(alpha,e); 
    const margin=40-6*alpha-2*exceptional.length-2*b-4*c;
    lower=Math.min(lower,alpha>4?-Infinity:margin);all++;
    if(alpha>4||margin<=0)open.push({t,a,d,b,c,e,alpha,raw,exceptional,possibleFives,margin});
   }
  }
 }
 return {all,lower,open};
}

const checked = scoreResidual(results, budget);
if (budget === 40) {
 const assert = require('node:assert/strict');
 assert.equal(results.length,40);
 assert.equal(results.filter(row=>row.found).length,22);
 assert.equal(results.reduce((n,row)=>n+row.found,0),240466);
 assert.equal(results.reduce((n,row)=>n+row.stars,0),220402);
 assert.equal(results.reduce((n,row)=>n+row.scored,0),18140);
 assert.equal(results.reduce((n,row)=>n+row.exactTs,0),2);
 assert.equal(results.reduce((n,row)=>n+row.surviving.length,0),1922);
 assert.equal(checked.all,2192);
 assert.equal(checked.open.length,18);
} else {
 console.error(JSON.stringify({budget, groups: results.length, checked: checked.all,
                                unresolved: checked.open.length}));
}
console.log(JSON.stringify(checked.open));
