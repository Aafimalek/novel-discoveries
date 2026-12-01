// Independent replay of the finite facts in sixteen-omissions.md.
// Closure lower bounds by brute force on local trace lattices (Bonferroni for
// overlapping regions), E_max by a graph sweep, final inequalities in integers
// scaled by 20 (or 8 for the weighted deep-triple sum).  Usage: node <file>
const pc = (x) => { let c = 0; while (x) { x &= x - 1; c++; } return c; };
const fail = (m) => { console.log('FAIL', m); process.exit(1); };
const ALL = [...Array(128).keys()];
const inside = (v, r) => ALL.filter((s) => (s & v) === s && pc(s) === r);
const M = (...p) => p.reduce((s, x) => s | (1 << x), 0);

// minimum #missing (rank >= 3) over subsets of `free`, with `holes` missing and
// everything else in `universe` present; closure tested inside `universe`.
function localMin(holes, free, universe, cap = Infinity) {
  let best = cap;
  const n = free.length;
  for (let m = 0; m < 2 ** n; m++) {
    let cnt = holes.length; for (let i = 0; i < n; i++) if (Math.floor(m / 2 ** i) % 2) cnt++;
    if (cnt >= best) continue;
    const miss = new Set(holes); free.forEach((s, i) => { if (Math.floor(m / 2 ** i) % 2) miss.add(s); });
    let ok = true;
    for (const w of miss) {
      const sub = universe.filter((s) => s !== w && (s & w) === s && !miss.has(s));
      for (let i = 0; i < sub.length && ok; i++) for (let j = i; j < sub.length; j++) if ((sub[i] | sub[j]) === w) { ok = false; break; }
      if (!ok) break;
    }
    if (ok) best = cnt;
  }
  return best;
}
const deepFours = (t) => [...Array(7).keys()].filter((x) => !(t >> x & 1)).map((x) => t | 1 << x);
const T0 = M(0, 1, 2);
const DF = deepFours(T0);
const deepTri = [...new Set(DF.flatMap((f) => inside(f, 3)))];
const deepRegion = [...DF, ...deepTri];
const deep = localMin(DF, deepTri, deepRegion);
const presentDeep = localMin(DF, deepTri.filter((s) => s !== T0), deepRegion);
console.log(`deep triple ${deep}, present deep triple ${presentDeep}`);
if (deep !== 13 || presentDeep !== 16) fail('deep');
const fiveRegion = (v) => [v, ...inside(v, 4), ...inside(v, 3)];
const five = localMin([M(0, 1, 2, 3, 4)], fiveRegion(M(0, 1, 2, 3, 4)).slice(1), fiveRegion(M(0, 1, 2, 3, 4)));
if (five !== 11) fail('five');
const inter = (A, B) => A.filter((x) => B.includes(x)).length;
let worst5 = Infinity;
for (const V of ALL.filter((s) => pc(s) === 5)) {
  let lb;
  if ((V & T0) === T0) {
    const universe = [...new Set([...deepRegion, ...fiveRegion(V)])];
    const holes = [...DF, V];
    const free = universe.filter((s) => !holes.includes(s));
    lb = localMin(holes, free, universe);
  } else lb = deep + five - inter(deepRegion, fiveRegion(V));
  worst5 = Math.min(worst5, lb);
}
console.log(`deep triple and a missing five: >= ${worst5}`);
if (worst5 <= 16) fail('deep five');
let worst4 = Infinity;
for (const F of ALL.filter((s) => pc(s) === 4 && !DF.includes(s))) {
  const universe = [...new Set([...deepRegion, F, ...inside(F, 3)])];
  const free = universe.filter((s) => s !== F && !DF.includes(s));
  worst4 = Math.min(worst4, localMin([...DF, F], free, universe));
}
console.log(`deep triple and a further four: >= ${worst4}`);
if (worst4 <= 14) fail('deep four');
for (const T1 of [M(0, 1, 3), M(0, 3, 4), M(3, 4, 5)]) {
  const r1 = [...new Set([...deepFours(T1), ...deepFours(T1).flatMap((f) => inside(f, 3))])];
  const lb = 2 * deep - inter(deepRegion, r1);
  if (lb <= 16) fail('two deep');
}
console.log('two deep triples: > 16');
// star: its 15 triples are forced; a five meets the star region in <= 6 triples
const star = ALL.filter((s) => pc(s) === 3 && (s & 1));
let worstStar5 = Infinity;
for (const V of ALL.filter((s) => pc(s) === 5)) worstStar5 = Math.min(worstStar5, 15 + five - inter(star, fiveRegion(V)));
console.log(`star: 15; star and a missing five: >= ${worstStar5}`);
if (worstStar5 <= 16) fail('star five');

// E_max
const pairs = []; for (let i = 0; i < 7; i++) for (let j = i + 1; j < 7; j++) pairs.push(M(i, j));
const tris = ALL.filter((s) => pc(s) === 3);
const EM = new Array(36).fill(0);
for (let g = 0; g < 1 << 21; g++) {
  let cov = 0n, e = 0;
  for (let k = 0; k < 21; k++) if (g >> k & 1) { e++; tris.forEach((t, i) => { if ((t & pairs[k]) === pairs[k]) cov |= 1n << BigInt(i); }); }
  let c = 0; let x = cov; while (x) { c += Number(x & 1n); x >>= 1n; }
  if (e > EM[c]) EM[c] = e;
}
for (let d = 1; d < 36; d++) EM[d] = Math.max(EM[d], EM[d - 1]);
console.log('E_max(0..16) =', EM.slice(0, 17).join(','));
if (EM[15] !== 6 || EM[16] !== 6 || EM[14] !== 4 || EM[12] !== 3) fail('emax');

// (A) scaled by 20: 20 Psi >= 640 + 80L - 20a - 40f - 12d - 20E - 5tL - 20rL
const A20 = (L, a, f, d, E, t, r) => 640 + 80 * L - 20 * a - 40 * f - 12 * d - 20 * E - 5 * t * L - 20 * r * L;
let cnt = 0, min5 = Infinity;
for (let m = 0; m <= 16; m++) for (let f = 0; f <= 1; f++) for (let a = 0; a <= m; a++) for (let d = 0; a + f + d <= m; d++) {
  if (f && (a < 4 || d < 6)) continue;
  for (let r = 0; 5 * r <= d && r <= 3; r++) for (let E = r; E <= EM[d]; E++) {
    cnt++;
    if (80 - 5 * (d - 5 * r) - 20 * r < 0) fail('slope N');
    for (let L = 5; L <= 300; L++) { const v = A20(L, a, f, d, E, d - 5 * r, r); if (v <= 0) fail('N'); if (L === 5) min5 = Math.min(min5, v / 20); }
  }
}
console.log(`(N) ${cnt} tuples positive, min ${min5} at L=5`);
for (let a = 4; a <= 6; a++) for (let d = 9; d <= 16 - a; d++) for (let r = 0; 4 * r <= d && r <= 3; r++) for (let E = r; E <= EM[d]; E++)
  for (let L = 5; L <= 300; L++) if (A20(L, a, 0, d, E, d - 4 * r, r) <= 0) fail('D2');
console.log('(D2) positive');
// (D3) weighted sum scaled by 8
for (const [pside, rep] of [[92, 0], [98, 1]]) for (let ein = 0; ein <= 2; ein++) for (let L = 5; L <= 300; L++) {
  const v = 8 * (pside - 40) + 88 * L - 9 * ein * L - 9 * L - 12 * L - 24 * rep * L;
  if (v <= 0) fail('D3');
}
console.log('(D3) positive');
// (P) present deep: 20*(67 - 4 - (35 - 0.4*13) - 6 - 13) + L*(80 - 5(13-5r) - 20r)
for (let r = 0; r <= 3; r++) for (let L = 5; L <= 300; L++) {
  const v = 20 * (67 - 4 - 6 - 13) - (700 - 8 * 13) + L * (80 - 5 * (13 - 5 * r) - 20 * r);
  if (v <= 0) fail('P');
}
console.log('(P) positive');
for (const [d, a] of [[15, 0], [16, 0], [15, 1]]) for (let r = 0; r <= 1; r++) for (let L = 5; L <= 300; L++)
  if (A20(L, a, 0, d, 6, d - 5 * r, r) - 40 <= 0) fail('X');
for (let L = 5; L <= 300; L++) {
  let mx = 0; for (let k = 0; k <= L; k++) for (let b = 1; b <= k + 1; b++) mx = Math.max(mx, 2 * b * L + b * (L - k) + k);
  if (mx > L * (2 * L + 3)) fail('M(2,1)');
  if (67 + 4 * L - 1 - 1 - (2 * L + 1) - 1 <= 0) fail('X rep');
}
console.log('(X) positive');
console.log('INDEPENDENT BUDGET-SIXTEEN CHECK PASSED');
