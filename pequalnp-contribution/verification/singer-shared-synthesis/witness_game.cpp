// Witness-aware Singer restriction game (free-restriction mode).
//
// Same game as minimax_peel.cpp "free" mode, except that a terminal star is
// worth 1 instead of 0 when it is incompatible with the witness pair
// (Q1, Q2), as defined in witness-merge-proof.md:
//   star with centre x and leaf set Y (|Y| >= 1) is incompatible iff
//   (x in Q2 or Y meets Q1) and (x in Q1 or Y meets Q2).
// A single vertex (or empty set) is worth 0.
//
// value(G)     = worth(G) if G is a star, else
//                min over circuit-forced S of 1 + max over responses;
// valueFree(G) = max(value(G), valueFree(C) for C a component of G - v).
//
// Input: the 45 incidence masks (26-bit wire numbering), then lines
// "orbit Q1 Q2" with reduced-quadrangle masks.  Output: one line per orbit.
#include <array>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using Mask = std::uint32_t;
constexpr int n = 24;
std::array<Mask, n> rel{};
std::vector<int8_t> memo(1u << n, -1), memoFree(1u << n, -1);
Mask W1 = 0, W2 = 0;   // witnesses in 24-bit numbering
bool useWorth = true;  // false reproduces minimax_peel.cpp "free" (control)
bool usePsi1 = false;  // mode "psi1": a non-star state is worth >= 2 unless a
                       // witness-compatible one-fanout decomposition exists

static Mask grow(Mask seed, Mask active) {
  for (;;) { Mask g = seed; for (int i = 0; i < n; ++i) if ((seed >> i) & 1) g |= rel[i] & active;
    if (g == seed) { return seed; }
    seed = g; }
}
static std::vector<Mask> components(Mask active) {
  std::vector<Mask> out; while (active) { Mask c = grow(active & -active, active); out.push_back(c); active &= ~c; } return out;
}
static int centre(Mask s) {  // -1 if not a star with >= 2 vertices
  int k = __builtin_popcount(s);
  for (int i = 0; i < n; ++i) if ((s >> i) & 1) if (__builtin_popcount(rel[i] & s) == k - 1) return i;
  return -1;
}
static bool isStar(Mask s) { return __builtin_popcount(s) <= 1 || centre(s) >= 0; }
static bool incompatible(int x, Mask Y) {
  Mask X = 1u << x;
  return ((X & W2) || (Y & W1)) && ((X & W1) || (Y & W2));
}
static int worth(Mask s) {
  if (!useWorth || __builtin_popcount(s) <= 1) return 0;
  int x = centre(s); assert(x >= 0);
  return incompatible(x, s & ~(1u << x)) ? 1 : 0;
}
// One-fanout decomposition test (witness-merge-proof.md), written
// independently of witness_fast.cpp: enumerate twin classes from vertices.
static bool psi1Possible(Mask s) {
  const Mask t1 = W1 & s, t2 = W2 & s, pts = (1u << 12) - 1;
  for (int v = 0; v < n; ++v) if ((s >> v) & 1) {
    Mask B = rel[v] & s, twins = 0;
    for (int u = 0; u < n; ++u) if ((s >> u) & 1 && (rel[u] & s) == B) twins |= 1u << u;
    if (__builtin_ctz(twins) != v) continue;   // handle each twin class once
    for (Mask S = twins; S; S = (S - 1) & twins) {
      Mask rest = s & ~S, A1 = 0, A2 = 0;
      Mask bside = (B & pts) ? pts : ~pts;
      for (int u = 0; u < n; ++u) if ((rest >> u) & 1 && (rel[u] & rest)) {
        if ((bside >> u) & 1) A1 |= 1u << u; else A2 |= 1u << u; }
      if (!A1 || !A2) continue;
      bool complete = true;
      for (int u = 0; u < n; ++u) {
        if ((A1 >> u) & 1 && (rel[u] & rest) != A2) complete = false;
        if ((A2 >> u) & 1 && (rel[u] & rest) != A1) complete = false; }
      if (!complete) continue;
      Mask C = B & ~A1;
      for (int o = 0; o < 2; ++o) {
        Mask sg = o ? t2 : t1, rh = o ? t1 : t2;
        if (!(sg & (A2 | S)) && !(rh & A1) && !((rh & S) && (rh & C))) return true; }
    }
  }
  return false;
}
static int valueFree(Mask s);
static int respond(Mask after) {
  int best = 0; for (Mask c : components(after)) best = std::max(best, valueFree(c)); return best;
}
static int value(Mask s) {
  if (memo[s] >= 0) return memo[s];
  if (isStar(s)) return memo[s] = (int8_t)worth(s);
  std::array<Mask, n> cls{};
  for (int i = 0; i < n; ++i) if ((s >> i) & 1) { Mask r = rel[i] & s; if (__builtin_popcount(r) == 1) cls[__builtin_ctz(r)] |= 1u << i; }
  int best = 127;
  auto consider = [&](int v) { if (v + 1 < best) best = v + 1; };
  for (int i = 0; i < n && best > 1; ++i) if ((s >> i) & 1) {      // S = {i}
    Mask S = 1u << i; int r = respond(s & ~S);
    for (int c = 0; c < n; ++c) if ((cls[c] >> i) & 1 && __builtin_popcount(cls[c]) > 1) {
      Mask rest = cls[c] & ~S; for (Mask e = rest; e; e = (e - 1) & rest) r = std::max(r, respond(s & ~(S | e))); }
    consider(r);
  }
  for (int c = 0; c < n && best > 1; ++c) { Mask C = cls[c]; if (__builtin_popcount(C) < 2) continue;
    for (Mask S = C; S; S = (S - 1) & C) { if (__builtin_popcount(S) < 2) continue;
      int r = respond(s & ~S); Mask rest = C & ~S;
      for (Mask e = rest; e; e = (e - 1) & rest) r = std::max(r, respond(s & ~(S | e)));
      consider(r); } }
  if (usePsi1 && best < 2 && !psi1Possible(s)) best = 2;
  return memo[s] = (int8_t)best;
}
static int valueFree(Mask s) {
  if (memoFree[s] >= 0) return memoFree[s];
  int best = value(s);
  for (int i = 0; i < n; ++i) if ((s >> i) & 1)
    for (Mask c : components(s & ~(1u << i))) best = std::max(best, valueFree(c));
  return memoFree[s] = (int8_t)best;
}
static Mask to24(unsigned long w) {
  assert(!(w & 1) && !(w >> 13 & 1) && w < (1ul << 26));
  Mask m = 0;
  for (int b = 1; b <= 12; ++b) if (w >> b & 1) m |= 1u << (b - 1);
  for (int b = 14; b <= 25; ++b) if (w >> b & 1) m |= 1u << (b - 2);
  return m;
}
int main(int argc, char** argv) {
  useWorth = !(argc > 1 && std::string(argv[1]) == "control");
  usePsi1 = argc > 1 && std::string(argv[1]) == "psi1";
  std::string line; int count = 0;
  while (count < 45 && std::getline(std::cin, line)) {
    unsigned e = std::stoul(line); int a = __builtin_ctz(e), b = __builtin_ctz(e & (e - 1));
    assert(__builtin_popcount(e) == 2 && 1 <= a && a <= 12 && 14 <= b && b <= 25);
    --a; b -= 2; rel[a] |= 1u << b; rel[b] |= 1u << a; ++count; }
  assert(count == 45);
  Mask full = (1u << n) - 1; assert(grow(1, full) == full);
  int orbit; unsigned long q1, q2; int lo = 127, hi = -1;
  while (std::cin >> orbit >> q1 >> q2) {
    W1 = to24(q1); W2 = to24(q2);
    std::fill(memo.begin(), memo.end(), -1); std::fill(memoFree.begin(), memoFree.end(), -1);
    int v = valueFree(full); lo = std::min(lo, v); hi = std::max(hi, v);
    std::cout << "orbit " << orbit << " value " << v << std::endl;
    if (!useWorth) break;
  }
  std::cout << (usePsi1 ? "witness-aware+psi1" : useWorth ? "witness-aware" : "control") << " min value " << lo << " max value " << hi
            << " => conjunction >= " << 23 + lo << " gates, shared list >= " << 22 + lo << "\n";
}
