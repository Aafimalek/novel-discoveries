// Independent check (no symmetry reduction, bitmask encoding) of the finite
// minima used in eight-omissions.md.  Usage: node replay-eight-budget-independent.mjs
const pc = (x) => { let c = 0; while (x) { x &= x - 1; c++; } return c; };
const all = [...Array(128).keys()];
const T = all.filter((m) => pc(m) === 3), F = all.filter((m) => pc(m) === 4);
function families(t, Fset, allowed = T) {
  const out = [];
  const go = (i, ch) => {
    if (ch.length === t) { out.push(ch.slice()); return; }
    for (let j = i; j < allowed.length; j++) {
      const x = allowed[j];
      if (ch.every((y) => pc(x & y) !== 2 || Fset.has(x | y))) { ch.push(x); go(j + 1, ch); ch.pop(); }
    }
  };
  go(0, []);
  return out;
}
function gain(R) {
  const r5 = new Set(), u4 = new Set();
  for (let i = 0; i < R.length; i++) for (let j = i + 1; j < R.length; j++) {
    const k = pc(R[i] & R[j]);
    if (k === 1) r5.add(R[i] | R[j]); else if (k === 2) u4.add(R[i] | R[j]);
  }
  return 3 * r5.size + u4.size;
}
const covers = (miss, f) => miss.filter((m) => (m & f) === m).length >= 3;
function minGain(t, a, extra) {
  let best = Infinity, n = 0;
  const Fs = a === 1 ? F.map((f) => [f]) : [];
  if (a === 2) for (let i = 0; i < F.length; i++) for (let j = i + 1; j < F.length; j++) Fs.push([F[i], F[j]]);
  for (const fl of Fs) {
    for (const R of families(t, new Set(fl))) {
      const others = T.filter((x) => !R.includes(x));
      const ok = fl.every((f) => covers(R, f)) ||
        (extra >= 1 && others.some((x) => fl.every((f) => covers([...R, x], f))));
      if (!ok) continue;
      n++; best = Math.min(best, gain(R));
    }
  }
  return [n, best];
}
const assert = (c, m) => { if (!c) { console.log('FAIL', m); process.exit(1); } };
assert(families(8, new Set()).length === 0, 'packing');
console.log('t=8 a=0 families: 0');
for (const [t, a, e, need] of [[5, 2, 1, 1], [6, 2, 0, 6], [7, 1, 0, 10]]) {
  const [n, b] = minGain(t, a, e);
  console.log(`t=${t} a=${a} extra<=${e}: ${n} labelled configurations, min gain ${b}, need ${need}`);
  assert(b >= need, `${t},${a}`);
}
const U = 0b11;
const g = families(3, new Set(), T.filter((x) => (x & U) !== U)).map(gain);
console.log(`exceptional o=3: ${g.length} configurations, min gain ${Math.min(...g)}, need 4`);
assert(Math.min(...g) >= 4, 'exceptional');
console.log('INDEPENDENT CHECK PASSED');
