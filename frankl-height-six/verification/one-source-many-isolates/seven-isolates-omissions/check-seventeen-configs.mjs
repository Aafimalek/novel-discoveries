// Independent check of the configurations C1, C2 in seventeen-obstruction.md.
// Checks union closure of P by enumerating the present subtraces of every
// missing trace (P contains all ranks 6, 7), counts omissions, and computes h by dynamic programming downward from the top.
const pc = (x) => { let c = 0; while (x) { x &= x - 1; c++; } return c; };
const bit = (...p) => p.reduce((s, x) => s | (1 << x), 0);
const T0 = bit(0, 1, 2), J = bit(3, 4, 5, 6);
const base = [T0];
for (let x = 3; x < 7; x++) { base.push(T0 | 1 << x); for (const t of [0, 1]) base.push((T0 & ~(1 << t)) | 1 << x); }
const configs = {
  C1: [...base, J, ...[4, 5, 6].map((j) => J & ~(1 << j))],
  C2: [...base, bit(0, 3, 4, 5), bit(3, 4, 5), bit(0, 3, 4), bit(0, 3, 5)],
};
const tallOf = { C1: [T0, J], C2: [T0, bit(0, 3, 4, 5)] };
let ok = true;
for (const [name, miss] of Object.entries(configs)) {
  const M = new Set(miss);
  const present = (s) => pc(s) >= 3 && !M.has(s);
  // full union closure: no missing trace is the union of two present subtraces
  for (const m of M) for (let a = m; a; a = (a - 1) & m) for (let b = a; b; b = (b - 1) & m)
    if (present(a) && present(b) && (a | b) === m) ok = false;
  // h(T): longest chain of present traces >= T, computed top-down
  const H = new Array(128).fill(0);
  for (let s = 127; s >= 0; s--) {
    let up = 0;
    for (let i = 0; i < 7; i++) if (!(s >> i & 1)) up = Math.max(up, H[s | 1 << i]);
    H[s] = up + (present(s) ? 1 : 0);
  }
  const hs = tallOf[name].map((t) => H[t]);
  console.log(`${name}: omissions ${M.size}, closure rule ${ok}, h of tall pair ${hs}`);
  if (M.size !== 17 || !ok || hs[0] !== 3 || hs[1] !== 3) { console.log('FAIL'); process.exit(1); }
}
console.log('INDEPENDENT SEVENTEEN CONFIGURATION CHECK PASSED');
