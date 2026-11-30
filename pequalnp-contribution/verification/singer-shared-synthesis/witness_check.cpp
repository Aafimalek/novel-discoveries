// Independent threshold check of the witness-aware Singer game (psi1 rules).
//
// Decides valueFree(G) >= K for each orbit (default K = 10) by a direct
// memoized AND/OR search, without the witness-free bracket used in
// witness_fast.cpp and without computing exact values.  Game definition:
// witness-merge-proof.md, section 4.
//   ge(s,k)     : value(s) >= k
//   geFree(s,k) : some connected induced subgraph H of s has value(H) >= k
// Memo per state: proven lower bound lo[s] (value >= lo) and upper bound
// hi[s] (value < hi), for both value and valueFree.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using Mask = std::uint32_t;
constexpr int n = 24;
constexpr Mask ALL = (1u << n) - 1, POINTS = (1u << 12) - 1;
std::array<Mask, n> adj{};
std::vector<uint8_t> vLo, vHi, fLo, fHi;
Mask T1w = 0, T2w = 0;

static Mask closure(Mask start, Mask within) {
  Mask seen = start, frontier = start;
  while (frontier) {
    Mask next = 0;
    for (Mask f = frontier; f; f &= f - 1) next |= adj[__builtin_ctz(f)];
    next &= within & ~seen; seen |= next; frontier = next;
  }
  return seen;
}
static bool starCentre(Mask s, int& c) {
  int k = __builtin_popcount(s);
  for (Mask t = s; t; t &= t - 1) { int v = __builtin_ctz(t);
    if (__builtin_popcount(adj[v] & s) == k - 1) { c = v; return true; } }
  return false;
}
static int worth(Mask s) {
  int c;
  if (__builtin_popcount(s) < 2) return 0;
  bool ok = starCentre(s, c); assert(ok);
  Mask leaves = s & ~(1u << c);
  bool cIn1 = (T1w >> c) & 1, cIn2 = (T2w >> c) & 1;
  bool orientA = !cIn2 && !(leaves & T1w);  // o1 = centre, o2 = OR(leaves)
  bool orientB = !cIn1 && !(leaves & T2w);  // o2 = centre, o1 = OR(leaves)
  return (orientA || orientB) ? 0 : 1;
}
// True if some witness-compatible one-fanout decomposition of s exists.
static bool oneFanout(Mask s) {
  Mask t1 = T1w & s, t2 = T2w & s;
  for (int v = 0; v < n; ++v) {
    if (!((s >> v) & 1)) continue;
    Mask nb = adj[v] & s, twin = 0;
    for (int u = 0; u < n; ++u) if (((s >> u) & 1) && (adj[u] & s) == nb) twin |= 1u << u;
    if ((twin & ((1u << v) - 1)) != 0) continue;  // v is the least member
    Mask sideOfB = (nb & POINTS) ? POINTS : (ALL & ~POINTS);
    for (Mask S = twin; S != 0; S = (S - 1) & twin) {
      Mask r = s & ~S, A1 = 0, A2 = 0;
      for (int u = 0; u < n; ++u) if (((r >> u) & 1) && (adj[u] & r)) ((sideOfB >> u) & 1 ? A1 : A2) |= 1u << u;
      if (A1 == 0 || A2 == 0) continue;
      bool biclique = true;
      for (int u = 0; u < n && biclique; ++u) {
        if ((A1 >> u) & 1) biclique = (adj[u] & r) == A2;
        else if ((A2 >> u) & 1) biclique = (adj[u] & r) == A1;
      }
      if (!biclique) continue;
      Mask C = nb & ~A1;
      // orientation A: o2 = OR(A2 u S) rejects t1, o1 rejects t2
      if (!(t1 & (A2 | S)) && !(t2 & A1) && !((t2 & S) && (t2 & C))) return true;
      // orientation B: outputs swapped
      if (!(t2 & (A2 | S)) && !(t1 & A1) && !((t1 & S) && (t1 & C))) return true;
    }
  }
  return false;
}
static bool geFree(Mask s, int k);
// Every forced move must leave a response r with geFree(r, k-1).
static bool allMovesAnswered(Mask s, int k) {
  std::array<Mask, n> leafClass{};
  for (int v = 0; v < n; ++v) if ((s >> v) & 1) { Mask nb = adj[v] & s;
    if (__builtin_popcount(nb) == 1) leafClass[__builtin_ctz(nb)] |= 1u << v; }
  auto answered = [&](Mask del, Mask ext) {
    // responses: delete del plus any subset of ext, keep any component
    Mask e = ext;
    for (;;) {
      Mask left = s & ~(del | e);
      while (left) { Mask comp = closure(left & -left, left); if (geFree(comp, k - 1)) return true; left &= ~comp; }
      if (e == 0) return false;
      e = (e - 1) & ext;
    }
  };
  for (int v = 0; v < n; ++v) if ((s >> v) & 1) {
    Mask ext = 0;
    for (int c = 0; c < n; ++c) if (((leafClass[c] >> v) & 1) && __builtin_popcount(leafClass[c]) >= 2) ext = leafClass[c] & ~(1u << v);
    if (!answered(1u << v, ext)) return false;
  }
  for (int c = 0; c < n; ++c) { Mask L = leafClass[c]; if (__builtin_popcount(L) < 2) continue;
    for (Mask del = L; del; del = (del - 1) & L) if (__builtin_popcount(del) >= 2 && !answered(del, L & ~del)) return false; }
  return true;
}
static bool ge(Mask s, int k) {
  if (k <= vLo[s]) return true;
  if (k >= vHi[s]) return false;
  bool res; int c;
  if (__builtin_popcount(s) < 2 || starCentre(s, c)) res = worth(s) >= k;
  else if (k <= 1) res = true;
  else if (k == 2 && !oneFanout(s)) res = true;
  else res = allMovesAnswered(s, k);
  if (res) vLo[s] = (uint8_t)k; else vHi[s] = (uint8_t)k;
  return res;
}
static bool geFree(Mask s, int k) {
  if (k <= fLo[s]) return true;
  if (k >= fHi[s]) return false;
  bool res = ge(s, k);
  for (int v = 0; v < n && !res; ++v) if ((s >> v) & 1) {
    Mask left = s & ~(1u << v);
    while (left && !res) { Mask comp = closure(left & -left, left); res = geFree(comp, k); left &= ~comp; }
  }
  if (res) fLo[s] = (uint8_t)k; else fHi[s] = (uint8_t)k;
  return res;
}
static Mask from26(unsigned long w) {
  assert(!(w & 1) && !((w >> 13) & 1) && w < (1ul << 26));
  return (Mask)(((w >> 1) & POINTS) | (((w >> 14) & POINTS) << 12));
}
int main(int argc, char** argv) {
  const int K = argc > 1 ? std::stoi(argv[1]) : 10;
  std::string line; int edges = 0;
  while (edges < 45 && std::getline(std::cin, line)) {
    unsigned long e = std::stoul(line); Mask m = from26(e);
    assert(__builtin_popcount(m) == 2 && (m & POINTS) && (m & ~POINTS));
    int a = __builtin_ctz(m), b = 31 - __builtin_clz(m); adj[a] |= 1u << b; adj[b] |= 1u << a; ++edges; }
  assert(edges == 45 && closure(1, ALL) == ALL);
  int orbit; unsigned long q1, q2, pass = 0, fail = 0;
  while (std::cin >> orbit >> q1 >> q2) {
    T1w = from26(q1); T2w = from26(q2);
    vLo.assign(1u << n, 0); fLo.assign(1u << n, 0); vHi.assign(1u << n, 100); fHi.assign(1u << n, 100);
    bool ok = geFree(ALL, K);
    (ok ? pass : fail)++;
    std::cout << "orbit " << orbit << (ok ? " value>=" : " value<") << K << std::endl;
  }
  std::cout << "threshold " << K << ": " << pass << " orbits reach it, " << fail << " do not\n";
}
