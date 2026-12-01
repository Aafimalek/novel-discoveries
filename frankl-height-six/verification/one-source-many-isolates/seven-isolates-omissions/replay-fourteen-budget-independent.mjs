// Independent replay of the finite facts in fourteen-omissions.md.
// Method differs from replay-fourteen-budget.py: closure lower bounds come from
// brute force over the local trace lattice of the forced holes, combined by
// Bonferroni; E_max by a separate graph sweep; slice maxima and all final
// inequalities in integers (scaled by 8L or 8).  Usage: node <this file>
const pc = (x) => { let c = 0; while (x) { x &= x - 1; c++; } return c; };
const fail = (m) => { console.log('FAIL', m); process.exit(1); };
const ALL = [...Array(128).keys()];
const inside = (v, r) => ALL.filter((s) => (s & v) === s && pc(s) === r);
const M = (...p) => p.reduce((s, x) => s | (1 << x), 0);

// Brute-force minimum of missing traces of rank >= 3 in `region`, given that
// `holes` are missing and `present` are present: every missing trace must not be
// the union of two present traces of rank >= 3 lying in region U holes.
function localMin(holes, region, present = []) {
  const free = region.filter((s) => !holes.includes(s) && !present.includes(s));
  const universe = [...new Set([...region, ...holes])];
  let best = Infinity;
  for (let m = 0; m < 2 ** free.length; m++) {
    const miss = new Set(holes);
    free.forEach((s, i) => { if (Math.floor(m / 2 ** i) % 2) miss.add(s); });
    if (miss.size >= best) continue;
    let ok = true;
    for (const w of miss) {
      const sub = universe.filter((s) => s !== w && (s & w) === s && !miss.has(s));
      for (let i = 0; i < sub.length && ok; i++) for (let j = i; j < sub.length; j++) if ((sub[i] | sub[j]) === w) { ok = false; break; }
      if (!ok) break;
    }
    if (ok) best = miss.size;
  }
  return best;
}
const fiveRegion = (v) => [v, ...inside(v, 4), ...inside(v, 3)];
const deepFours = (t) => [...Array(7).keys()].filter((x) => !(t >> x & 1)).map((x) => t | 1 << x);
const deepRegion = (t) => [...new Set([...deepFours(t), ...deepFours(t).flatMap((f) => inside(f, 3))])];
const V = M(0, 1, 2, 3, 4), T0 = M(0, 1, 2);
const five = localMin([V], fiveRegion(V));
const deep = localMin(deepFours(T0), deepRegion(T0));
const deepP = localMin(deepFours(T0), deepRegion(T0), [T0]);
console.log(`local minima: missing five ${five}, deep triple ${deep}, present deep triple ${deepP}`);
if (five !== 11 || deep !== 13 || deepP !== 16) fail('local minima');
const inter = (A, B) => A.filter((x) => B.includes(x)).length;
// Bonferroni: |M| >= |M & R1| + |M & R2| - |R1 & R2|
for (const W of [M(0, 1, 2, 3, 5), M(0, 1, 2, 5, 6)]) {
  const lb = 2 * five - inter(fiveRegion(V), fiveRegion(W));
  console.log(`two fives |V&W|=${pc(V & W)}: >= ${lb}`); if (lb <= 14) fail('two fives');
}
for (const T1 of [M(0, 1, 3), M(0, 3, 4), M(3, 4, 5)]) {
  const lb = 2 * deep - inter(deepRegion(T0), deepRegion(T1));
  console.log(`two deep triples |T0&T1|=${pc(T0 & T1)}: >= ${lb}`); if (lb <= 14) fail('two deep');
}
let worstExtra = Infinity;
for (const X of ALL.filter((s) => (pc(s) === 4 || pc(s) === 5) && !deepFours(T0).includes(s))) {
  let lb;
  if (pc(X) === 4) {
    const region = [...new Set([...deepRegion(T0), X, ...inside(X, 3)])];
    lb = localMin([...deepFours(T0), X], region);
  } else {
    lb = deep + five - inter(deepRegion(T0), fiveRegion(X));
  }
  worstExtra = Math.min(worstExtra, lb);
}
console.log(`deep triple plus a further missing four or five: >= ${worstExtra}`);
if (worstExtra <= 14) fail('deep extra');

// E_max(d)
const pairs = []; for (let i = 0; i < 7; i++) for (let j = i + 1; j < 7; j++) pairs.push(M(i, j));
const triples = ALL.filter((s) => pc(s) === 3);
const triOf = pairs.map((p) => triples.map((t, k) => ((t & p) === p ? k : -1)).filter((k) => k >= 0));
const EM = new Array(36).fill(0);
for (let g = 0; g < 1 << 21; g++) {
  const cov = new Set(); let e = 0;
  for (let k = 0; k < 21; k++) if (g >> k & 1) { e++; for (const t of triOf[k]) cov.add(t); }
  if (e > EM[cov.size]) EM[cov.size] = e;
}
for (let d = 1; d < 36; d++) EM[d] = Math.max(EM[d], EM[d - 1]);
console.log('E_max(0..14) =', EM.slice(0, 15).join(','));
if (EM.slice(0, 15).join(',') !== '0,0,0,0,0,1,1,1,1,2,2,2,3,3,4') fail('emax');

// Slice maxima, scaled by 8L: 8L*(A b + B(b(L-k)+k)/L) <= 8L*closed(L)
const closed8L = [[0, 1, (L) => 2 * L * L + 8 * L], [1, 1, (L) => 8 * L * (L + 2)], [1, 2, (L) => 9 * L * L + 24 * L],
  [-1, 2, (L) => L * L + 8 * L], [3, 2, (L) => 8 * L * (3 * L + 5)]];
for (let L = 1; L < 300; L++) for (let k = 0; k <= L; k++) for (let b = 1; b <= k + 1; b++)
  for (const [A, B, f] of closed8L) if (8 * L * A * b + 8 * B * (b * (L - k) + k) > f(L)) fail(`grid ${L} ${A} ${B}`);
console.log('slice maxima hold on the integer grid for L < 300');
for (let L = 1; L <= 4; L++) {
  const N = 1 << L; let fams = 0;
  for (let F = 1; F < 2 ** N; F++) {
    const mem = []; for (let s = 0; s < N; s++) if (Math.floor(F / 2 ** s) % 2) mem.push(s);
    const has = new Set(mem);
    if (!mem.every((x) => mem.every((y) => has.has(x | y)))) continue;
    const lt = (x, y) => x !== y && (x & y) === x;
    if (mem.some((x) => mem.some((y) => lt(x, y) && mem.some((z) => lt(y, z))))) continue;
    fams++;
    for (const [A, B, f] of closed8L) {
      const s = mem.reduce((acc, x) => acc + 8 * L * A + 8 * B * (L - pc(x)), 0);
      if (s > f(L)) fail(`family ${L}`);
    }
  }
  console.log(`L=${L}: ${fams} families obey all five slice bounds`);
}

// Final inequalities, scaled by 4: 4 Psi >= 12 + 16L - 4a - 8f + 4n - (d-n)L - 4Eo - 4rL
let cnt = 0, min5 = Infinity;
for (let m = 0; m <= 14; m++) for (let f = 0; f <= 1; f++) for (let a = 0; a <= m; a++) for (let d = 0; a + f + d <= m; d++) {
  if (f && (a < 4 || d < 6)) continue;
  for (let r = 0; r <= 3; r++) for (let n = 5 * r; n <= d; n++) for (let E = r; E <= EM[d]; E++) {
    cnt++;
    if (16 - (d - n) - 4 * r < 0) fail('slope');
    for (let L = 5; L <= 300; L++) {
      const v = 12 + 16 * L - 4 * a - 8 * f + 4 * n - (d - n) * L - 4 * (E - r) - 4 * r * L;
      if (v <= 0) fail(`nodeep ${[m, a, f, d, n, E, r, L]}`);
      if (L === 5) min5 = Math.min(min5, v / 4);
    }
  }
}
console.log(`no deep triple: ${cnt} tuples positive for 5 <= L <= 300, min ${min5} at L=5`);
let cntD = 0;
for (const d of [9, 10]) for (let r = 0; r <= 2; r++) for (let n = 4 * r; n <= d; n++) for (let E = r; E <= EM[d]; E++) {
  cntD++;
  for (let L = 5; L <= 300; L++) {
    const v = 12 + 16 * L - 16 + 4 * n - (d - n) * L - 4 * (E - r) - 4 * r * L;
    if (v <= 0) fail('deep2');
  }
}
console.log(`deep triple, slice height <= 2: ${cntD} tuples positive`);
// Deep triple, slice height three; everything scaled by 8.
let minDeep = Infinity;
for (const [extra, adj] of [['none', 0], ['side', 1], ['mixed', -1], ['J', -3]]) for (let ein = 0; ein <= 2; ein++) {
  for (let L = 5; L <= 300; L++) {
    let v = 8 * (128 - 3 - 20 - 8 - adj) + 8 * (11 * L + 9);  // P-side and the full trace
    v += 3 * 8 * (-2) - ein * 9 * L;                          // pairs of T0
    v += 4 * 8 * (-2);                                        // singletons of T0 and empty
    v += extra === 'J' ? 3 * 8 * (-5) + 8 * (-3 * L - 2) : 4 * 8 * (-5);
    v += -(9 * L + 24);                                       // J
    v += 12 * -(L + 8);                                       // fours with three J points
    if (v <= 0) fail(`deep3 ${extra} ${ein} ${L}`);
    if (L === 5) minDeep = Math.min(minDeep, v / 8);
  }
}
console.log(`deep triple, slice height three: weighted sum positive, min ${minDeep} at L=5`);
console.log('INDEPENDENT BUDGET-FOURTEEN CHECK PASSED');
