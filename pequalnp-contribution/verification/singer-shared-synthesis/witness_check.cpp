// Independent threshold check of the witness-aware Singer game.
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
constexpr int n = 24, MAX_LOCAL_WORTH = 3;
constexpr Mask ALL = (1u << n) - 1, POINTS = (1u << 12) - 1;
std::array<Mask, n> adj{};
std::vector<uint8_t> vLo, vHi, fLo, fHi;
Mask T1w = 0, T2w = 0;
bool usePathWorth = false;
bool useSixWorth = false;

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

// The exact orbit-0 path certificate applies to any induced P6 whose two
// restricted witnesses contain the certified masks, up to swapping the
// witnesses and reversing the path. Rejection passes to subsets by monotonicity.
static bool certifiedPath(Mask s) {
  if (__builtin_popcount(s) != 6) return false;
  int endpoint = -1;
  for (Mask todo = s; todo; todo &= todo - 1) {
    int v = __builtin_ctz(todo);
    int degree = __builtin_popcount(adj[v] & s);
    if (degree == 1) endpoint = v;
    else if (degree != 2) return false;
  }
  if (endpoint < 0) return false;

  std::array<Mask, 6> ordered{};
  Mask left = s, current = 1u << endpoint;
  for (auto& vertex : ordered) {
    if (__builtin_popcount(current) != 1) return false;
    vertex = current;
    left &= ~current;
    current = adj[__builtin_ctz(current)] & left;
  }
  auto containsMasks = [](Mask common, Mask bigger) {
    return ((T1w & bigger) == bigger && (T2w & common) == common) ||
           ((T2w & bigger) == bigger && (T1w & common) == common);
  };
  Mask forward = ordered[0] | ordered[2];
  Mask backward = ordered[5] | ordered[3];
  return containsMasks(forward, forward | ordered[5]) ||
         containsMasks(backward, backward | ordered[0]);
}
// The six-vertex census exhausts rank-two output tables on these shapes.
// For a subdivided claw the three remaining pairs use assignment bits in
// canonical graph-659 order (centre, two inner vertices, two far leaves, short leaf).
static bool certifiedSix(Mask s) {
  if (__builtin_popcount(s) != 6 || closure(s & -s, s) != s) return false;
  std::array<Mask, 6> verticesByDegree{};
  for (Mask todo = s; todo; todo &= todo - 1) {
    const int v = __builtin_ctz(todo);
    const int degree = __builtin_popcount(adj[v] & s);
    verticesByDegree[degree] |= 1u << v;
  }
  const Mask inner = verticesByDegree[2];
  if (inner == s ||
      (__builtin_popcount(inner) == 4 && __builtin_popcount(verticesByDegree[1]) == 2))
    return true;
  const Mask centre = verticesByDegree[3];
  if (__builtin_popcount(centre) != 1 || __builtin_popcount(inner) != 2 ||
      __builtin_popcount(verticesByDegree[1]) != 3)
    return false;
  const Mask near = adj[__builtin_ctz(centre)] & s;
  if ((near & inner) != inner) return false;
  const Mask left = inner & -inner, right = inner ^ left;
  const Mask farRight = (adj[__builtin_ctz(right)] & s) ^ centre;
  const Mask farLeft = (adj[__builtin_ctz(left)] & s) ^ centre;
  const std::array<Mask, 6> order{centre, left, right, farRight, farLeft, near ^ inner};
  const auto project = [&](Mask witness) {
    unsigned row = 0;
    for (unsigned i = 0; i < order.size(); ++i)
      if (witness & order[i]) row |= 1u << i;
    return UINT64_C(1) << row;
  };
  const auto first = project(T1w), second = project(T2w);
  constexpr std::array<std::array<std::uint64_t, 2>, 3> tables{{
      {UINT64_C(18369895542419290794), UINT64_C(18446744073659022588)},
      {UINT64_C(18369900232489893100), UINT64_C(18446738211079191210)},
      {UINT64_C(18374399485611407608), UINT64_C(18441958634032136106)},
  }};
  for (const auto& [a, b] : tables)
    if ((!(a & first) && !(b & second)) || (!(a & second) && !(b & first)))
      return false;
  return true;
}

static bool geFree(Mask s, int k);
// F is monotone under inclusion. Optional extensions are dominated by the
// unextended response, and the full leaf class dominates its forced subsets.
static bool allMovesAnswered(Mask s, int k) {
  std::array<Mask, n> leafClass{};
  for (Mask todo = s; todo; todo &= todo - 1) {
    const int v = __builtin_ctz(todo);
    const Mask neighbours = adj[v] & s;
    if (__builtin_popcount(neighbours) == 1)
      leafClass[__builtin_ctz(neighbours)] |= 1u << v;
  }
  const auto answered = [&](Mask deletion) {
    Mask left = s & ~deletion;
    while (left) {
      const Mask comp = closure(left & -left, left);
      if (geFree(comp, k - 1)) return true;
      left &= ~comp;
    }
    return false;
  };
  Mask singles = s;
  for (Mask leaves : leafClass)
    if (__builtin_popcount(leaves) >= 2) singles &= ~leaves;
  for (Mask todo = singles; todo; todo &= todo - 1)
    if (!answered(todo & -todo)) return false;
  for (Mask leaves : leafClass)
    if (__builtin_popcount(leaves) >= 2 && !answered(leaves)) return false;
  return true;
}
static bool ge(Mask s, int k) {
  if (k <= vLo[s]) return true;
  if (k >= vHi[s]) return false;
  bool res; int c;
  if (__builtin_popcount(s) < 2 || starCentre(s, c)) res = worth(s) >= k;
  else if (k <= 1) res = true;
  else if (k <= MAX_LOCAL_WORTH && usePathWorth && certifiedPath(s)) res = true;
  else if (k <= MAX_LOCAL_WORTH && useSixWorth && certifiedSix(s)) res = true;
  else if (k == 2 && !oneFanout(s)) res = true;
  else res = allMovesAnswered(s, k);
  if (res) vLo[s] = (uint8_t)k; else vHi[s] = (uint8_t)k;
  return res;
}
static bool geFree(Mask s, int k) {
  // Above all local worths, a winning adversarial deletion of s restricts
  // to one on every connected induced subgraph meeting the deletion.
  if (k > MAX_LOCAL_WORTH) return ge(s, k);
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
  if (argc > 2) {
    const std::string mode = argv[2];
    if (argc != 3 || (mode != "path6" && mode != "six")) {
      std::cerr << "usage: witness_check [threshold [path6|six]]\n";
      return 2;
    }
    usePathWorth = mode == "path6";
    useSixWorth = mode == "six";
  }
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
  return 0;
}
