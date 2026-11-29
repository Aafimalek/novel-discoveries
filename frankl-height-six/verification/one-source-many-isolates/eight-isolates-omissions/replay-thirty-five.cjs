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
  if(left&&sum+4*left<=max&&sum+4*left<3*a)return;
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


const assert = require('node:assert/strict');
const colex = [0], lower = new Set();
for (const f of fives.slice(0,5)) {
 for (const q of fours) if ((q & f) === q) lower.add(q);
 colex.push(lower.size);
}
assert.deepEqual(colex,[0,5,9,12,14,15]);
const results = tasks(35, colex).map(args => enumerate(...args, true));
assert.equal(results.length,24);
assert.deepEqual(results.map(row => row.max),
 [44,46,49,51,53,54,55,32,33,34,34,39,39,40,42,39,41,45,45,47,48,29,32,41]);
const residual = results.filter(row => row.max >= 3 * row.a);
assert.equal(residual.length,1);
const [{t,a,d,found}] = residual;
assert.deepEqual([t,a,d,found],[3,13,15,['240518398191']]);

const mask = BigInt(found[0]);
const missingFours = fours.filter((_,i) => mask & bit[i]);
const degrees = triples.map(t => missingFours.filter(f => (t & f) === t).length).sort((a,b) => b-a);
assert.equal(degrees.slice(0,14).reduce((a,b) => a+b,0),37);
assert.equal(degrees.slice(0,15).reduce((a,b) => a+b,0),39);
const allowedMissingFives =
 fives.filter(five => missingFours.filter(four => (four & five) === four).length >= 4);
assert.deepEqual(allowedMissingFives,[31,47,79,143]);

const requiredCounts = [];
for (let c=0;c<=1;c++) {
 for (let b=5*c;b<=35-a-d-c;b++) {
  for (let e=0;e<=t;e++) {
   if (40-8*e-2*b-4*c-2*(t-e)<=0) requiredCounts.push([b,c,e]);
  }
 }
}
assert.deepEqual(requiredCounts,[[6,1,3]]);
assert(allowedMissingFives.length < requiredCounts[0][0]);
console.log('24 projected groups verified. The only equality mask permits four missing fives but needs six.');
