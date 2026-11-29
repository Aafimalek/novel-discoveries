// Independent replay of the finite facts in twelve-omissions.md.
// Different method from replay-twelve-budget.py: closure minima are computed by
// brute force over the local trace lattice of each forced hole and combined by
// Bonferroni; slice sums by a separate brute force; the final inequality with
// integers scaled by four, over an explicit range of L.
// Usage: node replay-twelve-budget-independent.mjs
const pc = (x) => { let c = 0; while (x) { x &= x - 1; c++; } return c; };
const fail = (m) => { console.log('FAIL', m); process.exit(1); };
const subsetsOfRank = (v, r) => [...Array(128).keys()].filter((s) => (s & v) === s && pc(s) === r);

// Minimum number of missing traces among the rank-3..rank(v)-1 traces inside v,
// given that v itself is missing, the traces in `forcedMissing` are missing and
// those in `forcedPresent` are present, so that no missing trace inside v (or v)
// is the union of two present traces of rank >= 3 inside it.
function localMin(holes, forcedMissing = [], forcedPresent = []) {
  const region = new Set();
  for (const v of holes) for (let r = 3; r < pc(v); r++) for (const s of subsetsOfRank(v, r)) region.add(s);
  for (const v of holes) region.delete(v);
  const free = [...region].filter((s) => !forcedMissing.includes(s) && !forcedPresent.includes(s));
  let best = Infinity, arg = null;
  for (let m = 0; m < 1 << free.length; m++) {
    const missing = new Set([...holes, ...forcedMissing]);
    free.forEach((s, i) => { if (m >> i & 1) missing.add(s); });
    const present = (s) => !missing.has(s);
    let ok = true;
    for (const w of missing) {
      const sub = [...region, ...holes].filter((s) => (s & w) === s && s !== w && pc(s) >= 3 && present(s));
      for (let i = 0; i < sub.length && ok; i++) for (let j = i; j < sub.length; j++) if ((sub[i] | sub[j]) === w) { ok = false; break; }
      if (!ok) break;
    }
    if (ok) {
      const cnt = [...missing].filter((s) => pc(s) >= 3).length;
      if (cnt < best) { best = cnt; arg = m; }
    }
  }
  return best;
}
const M = (...p) => p.reduce((s, x) => s | (1 << x), 0);
const V = M(0, 1, 2, 3, 4);
const one = localMin([V]);
console.log(`missing five, local minimum inside it: ${one} (need 11)`);
if (one !== 11) fail('five');
// Two fives meeting in a four / a triple: the local regions share the traces of
// rank >= 3 inside the intersection (5 resp. 1 of them).
for (const [w, shared] of [[M(0, 1, 2, 3, 5), 5], [M(0, 1, 2, 5, 6), 1]]) {
  const inter = subsetsOfRank(V & w, 3).length + subsetsOfRank(V & w, 4).length;
  if (inter !== shared) fail('overlap');
  console.log(`two fives, |V&W|=${pc(V & w)}: at least ${2 * one - shared} > 12`);
  if (2 * one - shared <= 12) fail('two fives');
}
const T = M(0, 1, 2);
const fours = [3, 4, 5, 6].map((x) => T | 1 << x);
// The four fours are forced holes; count them and the triples inside them.
const tAbsent = localMinFours(fours, []);
const tPresent = localMinFours(fours, [T]);
function localMinFours(fs, pres) {
  const tri = [...new Set(fs.flatMap((f) => subsetsOfRank(f, 3)))];
  const free = tri.filter((s) => !pres.includes(s));
  let best = Infinity;
  for (let m = 0; m < 1 << free.length; m++) {
    const miss = new Set(free.filter((_, i) => m >> i & 1));
    const ok = fs.every((f) => subsetsOfRank(f, 3).filter((s) => !miss.has(s)).length <= 1);
    if (ok) best = Math.min(best, miss.size + fs.length);
  }
  return best;
}
console.log(`all four fours above a triple missing: ${tAbsent} (need 13); triple present: ${tPresent} (need 16)`);
if (tAbsent !== 13 || tPresent !== 16) fail('triple');
// Present four with its three fives missing: Bonferroni over three regions,
// pairwise sharing the 5 traces of rank >= 3 inside the four.
const lb3 = 3 * one - 3 * 5;
console.log(`present four with all three fives missing: at least ${lb3} > 12`);
if (lb3 <= 12) fail('four');

// Slice sums for union-closed families of height <= 2 on L <= 4 leaves.
for (let L = 1; L <= 4; L++) {
  const N = 1 << L; let fams = 0;
  for (let F = 1; F < 2 ** N; F++) {
    const mem = []; for (let s = 0; s < N; s++) if (Math.floor(F / 2 ** s) % 2) mem.push(s);
    const has = new Set(mem);
    if (!mem.every((x) => mem.every((y) => has.has(x | y)))) continue;
    const below = (x, y) => x !== y && (x & y) === x;
    if (mem.some((x) => mem.some((y) => below(x, y) && mem.some((z) => below(y, z))))) continue;
    fams++;
    // scaled by 4L: sum(mu) * 4 <= L*(L+4) ; sum(L+mu) <= L*(L+2)
    const mu = mem.reduce((s, x) => s + L - pc(x), 0);
    if (4 * mu > L * (L + 4)) fail(`slice0 ${L} ${mem}`);
    if (mem.length * L + mu > L * (L + 2)) fail(`slice1 ${L} ${mem}`);
  }
  console.log(`L=${L}: ${fams} families satisfy both slice bounds`);
}
for (let L = 1; L < 500; L++) for (let k = 0; k <= L; k++) {
  if (4 * ((k + 1) * (L - k) + k) > L * (L + 4)) fail('grid0');
  if ((k + 1) * L + (k + 1) * (L - k) + k > L * (L + 2)) fail('grid1');
}
console.log('real maxima L/4+1 and L+2 dominate the integer grid for L < 500');

// Final inequality: 4*Psi >= 12 + 16L - 4a - 8f + 4n - (d-n)L - 4Eo - 4rL.
let tuples = 0, minAt5 = Infinity;
for (let f = 0; f <= 1; f++) for (let a = 0; a <= 12; a++) for (let d = 0; a + f + d <= 12; d++) {
  if (f === 1 && (a < 4 || d < 6)) continue;
  for (let r = 0; r <= 3; r++) for (let n = 5 * r; n <= d; n++) for (let E = r; 5 * E <= 3 * d; E++) {
    const Eo = E - r; tuples++;
    for (let L = 5; L <= 400; L++) {
      const v = 12 + 16 * L - 4 * a - 8 * f + 4 * n - (d - n) * L - 4 * Eo - 4 * r * L;
      if (v <= 0) fail(`psi ${[a, f, d, n, Eo, r, L]}`);
      if (L === 5) minAt5 = Math.min(minAt5, v / 4);
    }
    if (16 - (d - n) - 4 * r < 0) fail('slope');
  }
}
console.log(`${tuples} tuples, Psi > 0 for 5 <= L <= 400 and slope >= 0; min at L=5 is ${minAt5}`);
console.log('INDEPENDENT BUDGET-TWELVE CHECK PASSED');
