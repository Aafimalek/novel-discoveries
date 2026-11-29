// Read the JSON produced by enumerate-forty.cjs.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const rows = JSON.parse(fs.readFileSync(process.argv[2], 'utf8'));
const pop = n => n.toString(2).replace(/0/g, '').length;
const masks = Array.from({length:256}, (_,i)=>i);
const rank = k => masks.filter(x=>pop(x)===k);
const triples = rank(3), fours = rank(4), fives = rank(5), sixes = rank(6);
const subset = (x,y) => (x&y)===x;

assert.equal(rows.length,18);
const byMask = new Map();
for (const row of rows) {
  const entry = byMask.get(row.raw) ?? [];
  entry.push(row);
  byMask.set(row.raw, entry);
}
assert.equal(byMask.size,6);

for (const [raw, candidates] of byMask) {
  assert.equal(candidates.length,3);
  assert.deepEqual(candidates.map(({d,b,margin})=>[d,b,margin]),[[16,6,0],[16,7,-2],[17,6,0]]);
  for (const {t,a,c,e,alpha,exceptional} of candidates) {
    assert.deepEqual([t,a,c,e,alpha],[3,16,1,3,3]);
    assert.deepEqual(exceptional,[7,11,13]);
  }

  const mask = BigInt(raw);
  const missingFours = fours.filter((_,i)=>mask & (1n<<BigInt(i)));
  const possibleFives = fives.filter(f=>missingFours.filter(q=>subset(q,f)).length>=4);
  assert.equal(possibleFives.length,7);
  assert(candidates.every(row=>JSON.stringify(row.possibleFives)===JSON.stringify(possibleFives)));
  const possibleSixes = sixes.filter(q=>possibleFives.filter(f=>subset(f,q)).length>=5);
  assert.equal(possibleSixes.length,1);
  const [missingSix] = possibleSixes;
  const forcedFives = possibleFives.filter(f=>subset(f,missingSix));
  assert.equal(forcedFives.length,5);
  const exceptional = candidates[0].exceptional;
  const union = exceptional[0]|exceptional[1];
  assert.equal(pop(union),4);
  assert(exceptional.every((x,i)=>exceptional.slice(i+1).every(y=>(x|y)===union)));
  assert.equal(forcedFives.filter(f=>subset(union,f)).length,2);
  // When b=6, five forced fives plus at most one additional omission leave a present five above the union.
  assert(40-6-2*3-2*6-4>0);

  // When b=7, the degree sum forces the sixteen missing triples exactly.
  const degrees = triples.map(q=>[q,missingFours.filter(f=>subset(q,f)).length]).sort((a,b)=>b[1]-a[1]);
  assert.equal(degrees.slice(0,16).reduce((sum,x)=>sum+x[1],0),48);
  assert(degrees[15][1]>degrees[16][1]);
  const missing = new Set([...degrees.slice(0,16).map(x=>x[0]),...missingFours,...possibleFives,missingSix]);
  assert.equal(missing.size,40);
  assert(exceptional.every(q=>missing.has(q)));
  const known = masks.filter(x=>pop(x)>=3&&!missing.has(x)).sort((a,b)=>pop(b)-pop(a));
  assert.equal(known.length,179);

  // Longest present chain on known ranks, and from every possible top trace of an avoiding chain.
  const chainAt = new Map();
  for (const q of known) {
    const longer = known.filter(x=>x!==q&&subset(q,x)).map(x=>chainAt.get(x));
    assert(longer.every(Number.isInteger));
    chainAt.set(q,1+Math.max(0,...longer));
  }
  const chainAbove = masks.map(q=>Math.max(0,...known.filter(x=>subset(q,x)).map(x=>chainAt.get(x))));
  assert(exceptional.every(q=>chainAbove[q]>=4));

  for (const leaves of [4,5]) {
    const positiveBudget = 10-2*leaves;
    const maxFives = Math.floor(positiveBudget/2);
    const minimumSumOfExceptionSlices = 4*leaves-2;
    assert(minimumSumOfExceptionSlices-2*(leaves+1)>=2);
    let lowerCapacity=0;
    for (const q of masks.filter(x=>pop(x)<=4)) {
      const joins = [...new Set(exceptional.filter(t=>!subset(q,t)).map(t=>t|q))];
      if (joins.some(j=>chainAbove[j]>=4||pop(j)>=6) ||
          joins.filter(j=>pop(j)===5).length>maxFives) continue;
      const h=chainAbove[q];
      lowerCapacity += h>=6 ? 0 : h>=5 ? 1 : h>=4 ? leaves+1 : 2**leaves;
    }
    // Top excess costs eight, so the top slice has exactly leaves+1 members.
    // All ranks six and seven are empty, and rank five has at most maxFives members globally.
    const avoidingCapacity = lowerCapacity + maxFives + leaves+1;
    assert.equal(avoidingCapacity, leaves===4 ? 44 : 59);
    assert(avoidingCapacity<known.length);
  }
}
console.log('All 18 residual cases excluded. In the last six, source-avoiding capacity is at most 44 or 59, versus 179 known source traces.');
