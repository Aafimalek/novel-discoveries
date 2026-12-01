// Exact value of the Singer restriction game when the prover, not a fixed
// rule, chooses the surviving component (and optional leaf-class extension).
// value(G) = 0 if G is a star; else min over circuit-forced S of
//            1 + max over prover responses R of value(R).
// Mode "fixed" reproduces the published rule (largest component, extension to
// the full class, single-vertex and full-class moves) as a control.
#include <array>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <string>
#include <vector>
using Mask = std::uint32_t;
constexpr int n = 24;
std::array<Mask, n> rel{};
std::vector<int8_t> memo(1u << n, -1);
bool fixedMode = false;
bool freeMode = false;  // prover may delete any vertices for free
std::vector<int8_t> memoFree(1u << n, -1);
static int valueFree(Mask s);

static Mask grow(Mask seed, Mask active) {
  for (;;) { Mask g = seed; for (int i = 0; i < n; ++i) if ((seed >> i) & 1) g |= rel[i] & active;
    if (g == seed) { return seed; } seed = g; }
}
static std::vector<Mask> components(Mask active) {
  std::vector<Mask> out; while (active) { Mask c = grow(active & -active, active); out.push_back(c); active &= ~c; } return out;
}
static Mask largest(Mask active) {  // published tie rule: first maximal by smallest index
  Mask best = 0; for (Mask c : components(active)) if (__builtin_popcount(c) > __builtin_popcount(best)) best = c; return best;
}
static bool isStar(Mask s) {
  int k = __builtin_popcount(s); if (k <= 1) return true;
  for (int i = 0; i < n; ++i) if ((s >> i) & 1) if (__builtin_popcount(rel[i] & s) == k - 1) return true;
  return false;
}
static int value(Mask s);
static int respond(Mask after) {  // prover's best response after deleting S (and extension)
  if (after == 0) return 0;
  if (fixedMode) return value(largest(after));
  if (freeMode) { int best = 0; for (Mask c : components(after)) best = std::max(best, valueFree(c)); return best; }
  int best = 0; for (Mask c : components(after)) best = std::max(best, value(c)); return best;
}
static int value(Mask s) {
  if (memo[s] >= 0) return memo[s];
  if (isStar(s)) return memo[s] = 0;
  std::array<Mask, n> cls{};
  for (int i = 0; i < n; ++i) if ((s >> i) & 1) { Mask r = rel[i] & s; if (__builtin_popcount(r) == 1) cls[__builtin_ctz(r)] |= 1u << i; }
  int best = 127;
  auto consider = [&](int v) { if (v + 1 < best) best = v + 1; };
  for (int i = 0; i < n && best > 1; ++i) if ((s >> i) & 1) {      // single vertex S = {i}
    Mask S = 1u << i; int r = respond(s & ~S);
    if (!fixedMode) for (int c = 0; c < n; ++c) if ((cls[c] >> i) & 1 && __builtin_popcount(cls[c]) > 1) {
      // optional extension to any superset of {i} inside its leaf class
      Mask rest = cls[c] & ~S; for (Mask e = rest; e; e = (e - 1) & rest) r = std::max(r, respond(s & ~(S | e))); }
    consider(r);
  }
  for (int c = 0; c < n && best > 1; ++c) { Mask C = cls[c]; if (__builtin_popcount(C) < 2) continue;
    if (fixedMode) { consider(respond(s & ~C)); continue; }
    for (Mask S = C; S; S = (S - 1) & C) { if (__builtin_popcount(S) < 2) continue;
      int r = respond(s & ~S); Mask rest = C & ~S;
      for (Mask e = rest; e; e = (e - 1) & rest) r = std::max(r, respond(s & ~(S | e)));
      consider(r); } }
  return memo[s] = (int8_t)best;
}
// valueFree(s): best over connected induced subgraphs H of s of the game value
// of H, where after every forced deletion the prover again restricts freely.
static int valueFree(Mask s) {
  if (memoFree[s] >= 0) return memoFree[s];
  int best = value(s);  // play the forced game on s itself (responses use valueFree)
  for (int i = 0; i < n; ++i) if ((s >> i) & 1)
    for (Mask c : components(s & ~(1u << i))) best = std::max(best, valueFree(c));
  return memoFree[s] = (int8_t)best;
}
int main(int argc, char** argv) {
  fixedMode = argc > 1 && std::string(argv[1]) == "fixed";
  freeMode = argc > 1 && std::string(argv[1]) == "free";
  unsigned e; int count = 0;
  while (std::cin >> e) { int a = __builtin_ctz(e), b = __builtin_ctz(e & (e - 1));
    assert(1 <= a && a <= 12 && 14 <= b && b <= 25); --a; b -= 2; rel[a] |= 1u << b; rel[b] |= 1u << a; ++count; }
  assert(count == 45);
  Mask full = (1u << n) - 1; assert(grow(1, full) == full);
  int v = freeMode ? valueFree(full) : value(full);
  std::cout << (fixedMode ? "fixed-rule" : freeMode ? "free-restriction" : "prover-choice") << " game value " << v
            << " => conjunction >= " << 23 + v << " gates, shared list >= " << 22 + v << "\n";
}
