// Fast exact solver for the witness-aware Singer restriction game.
//
// Computes the same values as witness_game.cpp, using the witness-free game
// (worth 0 everywhere, computed once and shared by all orbits) as a bracket:
//   V0(s) <= Vw(s) <= V0(s) + 1  and  F0(s) <= Fw(s) <= F0(s) + 1,
// which holds by induction because every worth lies in {0, 1}.
// All pruning below is exact: a branch is skipped only when the bracket
// proves it cannot change the min or max being computed.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using Mask = std::uint32_t;
constexpr int n = 24;
std::array<Mask, n> rel{};
std::vector<int8_t> V0(1u << n, -1), F0(1u << n, -1), Vw(1u << n, -1), Fw(1u << n, -1);
Mask W1 = 0, W2 = 0;

static Mask grow(Mask seed, Mask active) {
  for (;;) {
    Mask g = seed;
    for (int i = 0; i < n; ++i) if ((seed >> i) & 1) g |= rel[i] & active;
    if (g == seed) { return seed; }
    seed = g;
  }
}
static int components(Mask active, Mask* out) {
  int k = 0;
  while (active) { Mask c = grow(active & -active, active); out[k++] = c; active &= ~c; }
  return k;
}
static int centre(Mask s) {
  int k = __builtin_popcount(s);
  for (int i = 0; i < n; ++i) if ((s >> i) & 1) if (__builtin_popcount(rel[i] & s) == k - 1) return i;
  return -1;
}
static bool isStar(Mask s) { return __builtin_popcount(s) <= 1 || centre(s) >= 0; }
static int worth(Mask s) {
  if (__builtin_popcount(s) <= 1) return 0;
  int x = centre(s);
  Mask X = 1u << x, Y = s & ~X;
  return (((X & W2) || (Y & W1)) && ((X & W1) || (Y & W2))) ? 1 : 0;
}

// One-fanout decomposition (witness-merge-proof.md): s = K(S,B) u K(A1,A2)
// with S a nonempty twin set, B = N(S), s - S = biclique K(A1,A2) plus
// isolated vertices, A1 on the side of B, and one orientation satisfying the
// witness conditions.  Returns true when such a decomposition exists.
bool usePsi1 = false;
static bool psi1Possible(Mask s) {
  const Mask lines = ((1u << 12) - 1) << 12;
  Mask seen = 0;
  for (Mask todo = s; todo; todo &= todo - 1) {
    int v = __builtin_ctz(todo);
    if ((seen >> v) & 1) continue;
    const Mask B = rel[v] & s;
    Mask cls = 0;
    for (Mask u = s; u; u &= u - 1) { int w = __builtin_ctz(u); if ((rel[w] & s) == B) cls |= 1u << w; }
    seen |= cls;
    const Mask sideB = (B & lines) ? lines : ~lines & ((1u << n) - 1);
    for (Mask S = cls; S; S = (S - 1) & cls) {
      const Mask r = s & ~S;
      Mask live = 0;
      for (Mask u = r; u; u &= u - 1) { int w = __builtin_ctz(u); if (rel[w] & r) live |= 1u << w; }
      const Mask A1 = live & sideB, A2 = live & ~sideB;
      if (A1 == 0 || A2 == 0) continue;
      bool ok = true;
      for (Mask u = live; u && ok; u &= u - 1) { int w = __builtin_ctz(u);
        ok = (rel[w] & r) == (((A1 >> w) & 1) ? A2 : A1); }
      if (!ok) continue;
      const Mask C = B & ~A1;
      auto good = [&](Mask rejByOr, Mask rejByE) {   // rejByOr: assignment OR(A2 u S) rejects
        rejByOr &= s; rejByE &= s;
        return (rejByOr & (A2 | S)) == 0 && (rejByE & A1) == 0 && !((rejByE & S) && (rejByE & C));
      };
      if (good(W1, W2) || good(W2, W1)) return true;
    }
  }
  return false;
}

// Forced moves of state s: list of (base deletion S, optional extension class rest).
// Each forced move yields responses s & ~(S | e) for e ranging over subsets of rest
// (including e = 0).
struct Move { Mask S, rest; };
static int forcedMoves(Mask s, Move* out) {
  std::array<Mask, n> cls{};
  for (int i = 0; i < n; ++i) if ((s >> i) & 1) {
    Mask r = rel[i] & s; if (__builtin_popcount(r) == 1) cls[__builtin_ctz(r)] |= 1u << i; }
  int k = 0;
  for (int i = 0; i < n; ++i) if ((s >> i) & 1) {
    Mask S = 1u << i, rest = 0;
    for (int c = 0; c < n; ++c) if ((cls[c] >> i) & 1 && __builtin_popcount(cls[c]) > 1) rest = cls[c] & ~S;
    out[k++] = {S, rest};
  }
  for (int c = 0; c < n; ++c) { Mask C = cls[c]; if (__builtin_popcount(C) < 2) continue;
    for (Mask S = C; S; S = (S - 1) & C) if (__builtin_popcount(S) >= 2) out[k++] = {S, C & ~S}; }
  return k;
}

// ---------- witness-free game (shared by all orbits) ----------
static int f0(Mask s);
static int v0(Mask s) {
  if (V0[s] >= 0) return V0[s];
  if (isStar(s)) return V0[s] = 0;
  std::vector<Move> mv(4096); int k = forcedMoves(s, mv.data());
  int best = 127; Mask comp[n];
  for (int m = 0; m < k && best > 1; ++m) {
    int r = 0; Mask rest = mv[m].rest, e = rest;
    for (;;) {
      int q = components(s & ~(mv[m].S | e), comp);
      for (int j = 0; j < q; ++j) r = std::max(r, f0(comp[j]));
      if (e == 0) break;
      e = (e - 1) & rest;
    }
    best = std::min(best, r + 1);
  }
  return V0[s] = (int8_t)best;
}
static int f0(Mask s) {
  if (F0[s] >= 0) return F0[s];
  int best = v0(s); Mask comp[n];
  for (int i = 0; i < n; ++i) if ((s >> i) & 1) {
    int q = components(s & ~(1u << i), comp);
    for (int j = 0; j < q; ++j) best = std::max(best, f0(comp[j]));
  }
  return F0[s] = (int8_t)best;
}

// ---------- witness-aware game, bracketed by the witness-free values ----------
static int fw(Mask s);
static int vw(Mask s) {
  if (Vw[s] >= 0) return Vw[s];
  if (isStar(s)) return Vw[s] = (int8_t)worth(s);
  const int lo = v0(s);
  std::vector<Move> mv(4096); int k = forcedMoves(s, mv.data());
  int best = lo + 1;  // upper bound of the bracket
  Mask comp[n];
  for (int m = 0; m < k && best > lo; ++m) {
    // This move improves best only if every response has Fw <= best - 2.
    // Since Fw >= F0, skip if some response has F0 >= best - 1.
    bool dead = false; Mask rest = mv[m].rest, e = rest;
    for (;;) {
      int q = components(s & ~(mv[m].S | e), comp);
      for (int j = 0; j < q && !dead; ++j) if (f0(comp[j]) >= best - 1) dead = true;
      if (dead || e == 0) break;
      e = (e - 1) & rest;
    }
    if (dead) continue;
    // Now every response has F0 <= best - 2; exact check of Fw <= best - 2.
    e = rest;
    for (;;) {
      int q = components(s & ~(mv[m].S | e), comp);
      for (int j = 0; j < q && !dead; ++j)
        if (f0(comp[j]) == best - 2 && fw(comp[j]) >= best - 1) dead = true;
      if (dead || e == 0) break;
      e = (e - 1) & rest;
    }
    if (dead) continue;
    // Max response r satisfies r + 1 <= best - 1; compute it exactly.
    int r = 0; e = rest;
    for (;;) {
      int q = components(s & ~(mv[m].S | e), comp);
      for (int j = 0; j < q; ++j) r = std::max(r, fw(comp[j]));
      if (e == 0) break;
      e = (e - 1) & rest;
    }
    best = std::min(best, r + 1);
  }
  if (usePsi1 && best < 2 && !psi1Possible(s)) best = 2;
  assert(best >= lo && best <= lo + 1);
  return Vw[s] = (int8_t)best;
}
static int fw(Mask s) {
  if (Fw[s] >= 0) return Fw[s];
  const int hi = f0(s) + 1;
  int best = vw(s); Mask comp[n];
  for (int i = 0; i < n && best < hi; ++i) if ((s >> i) & 1) {
    int q = components(s & ~(1u << i), comp);
    for (int j = 0; j < q && best < hi; ++j) if (f0(comp[j]) + 1 > best) best = std::max(best, fw(comp[j]));
  }
  assert(best >= f0(s) && best <= hi);
  return Fw[s] = (int8_t)best;
}
static Mask to24(unsigned long w) {
  assert(!(w & 1) && !(w >> 13 & 1) && w < (1ul << 26));
  Mask m = 0;
  for (int b = 1; b <= 12; ++b) if (w >> b & 1) m |= 1u << (b - 1);
  for (int b = 14; b <= 25; ++b) if (w >> b & 1) m |= 1u << (b - 2);
  return m;
}
int main(int argc, char** argv) {
  usePsi1 = argc > 1 && std::string(argv[1]) == "psi1";
  std::string line; int count = 0;
  while (count < 45 && std::getline(std::cin, line)) {
    unsigned e = std::stoul(line); int a = __builtin_ctz(e), b = __builtin_ctz(e & (e - 1));
    assert(__builtin_popcount(e) == 2 && 1 <= a && a <= 12 && 14 <= b && b <= 25);
    --a; b -= 2; rel[a] |= 1u << b; rel[b] |= 1u << a; ++count; }
  assert(count == 45);
  const Mask full = (1u << n) - 1; assert(grow(1, full) == full);
  std::cout << "witness-free value " << f0(full) << std::endl;
  int orbit; unsigned long q1, q2; int lo = 127, hi = -1, orbits = 0;
  while (std::cin >> orbit >> q1 >> q2) {
    W1 = to24(q1); W2 = to24(q2);
    std::fill(Vw.begin(), Vw.end(), -1); std::fill(Fw.begin(), Fw.end(), -1);
    int v = fw(full); lo = std::min(lo, v); hi = std::max(hi, v); ++orbits;
    std::cout << "orbit " << orbit << " value " << v << std::endl;
  }
  std::cout << (usePsi1 ? "psi1 " : "") << "witness-aware orbits " << orbits << " min value " << lo << " max value " << hi
            << " => conjunction >= " << 23 + lo << " gates, shared list >= " << 22 + lo << "\n";
}
