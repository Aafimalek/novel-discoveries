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
const results = tasks(36, colex).map(args => enumerate(...args, true));
assert.equal(results.length,28);
assert.deepEqual(results.map(x=>x.max), [45,47,50,52,55,56,57,57,34,35,36,35,35,40,41,41,43,44,40,42,46,47,48,49,49,30,33,43]);
const residual=results.filter(x=>x.candidates);
assert.deepEqual(residual.map(x=>[x.t,x.a,x.d,x.found.length]),
 [[5,15,21,1],[3,13,16,1],[2,10,15,8],[2,11,14,4]]);
for (const row of residual) {
  const {t,a,d}=row;
  for (const raw of row.found) {
    const missing=fours.filter((_,i)=>BigInt(raw)&bit[i]);
    const deg=triples.map(x=>missing.filter(y=>(x&y)===x).length).sort((a,b)=>b-a);
    const min=deg.findIndex((_,i)=>deg.slice(0,i+1).reduce((p,q)=>p+q,0)>=3*a)+1;
    const maxF=fives.filter(x=>missing.filter(y=>(x&y)===y).length>=4).length;
    let combos=[];
    if(t<5)for(let h=min;h<=d;h++)for(let c=0;c<=1;c++)for(let b=5*c;b<=Math.min(a,maxF,36-a-h-c);b++)for(let e=0;e<=Math.min(t,h);e++){
      if((!c||a>=10&&h>=10)&&40-8*e-2*b-4*c-2*(t-e)<=0)combos.push([h,b,c,e]);
    }
    assert(min>0);
    if(t===5){
      assert.equal(min,21);
      assert.equal(maxF,0);
      const pair=missing.reduce((a,b)=>a&b,255);
      assert.equal(pop(pair),2);
      assert.deepEqual(missing,fours.filter(q=>(q&pair)===pair));
      assert.deepEqual(deg.slice(0,21),[...Array(6).fill(5),...Array(15).fill(1)]);
    } else {
      assert.deepEqual(combos,[]);
    }
  }
}
console.log('28 groups verified; only the full pair star remains at budget 36.');
