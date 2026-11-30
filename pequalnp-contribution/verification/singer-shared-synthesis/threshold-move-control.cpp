// Exercise the production threshold recurrence on arbitrary small bipartite graphs.
#define main witness_threshold_cli
#include "witness_check.cpp"
#undef main

int main() {
  unsigned left, right, edges, mode;
  Mask first, second;
  while (std::cin >> left >> right >> edges >> mode >> first >> second) {
    assert(left > 0 && left <= 6 && right > 0 && right <= 6 && mode <= 2);
    adj.fill(0);
    for (unsigned i = 0; i < edges; ++i) {
      unsigned u, v;
      if (!(std::cin >> u >> v) || u >= left || v >= right) return 2;
      adj[u] |= 1u << (12 + v);
      adj[12 + v] |= 1u << u;
    }
    const Mask all = (1u << (left + right)) - 1;
    const Mask leftMask = (1u << left) - 1;
    const auto sparsify = [&](Mask dense) {
      return (dense & leftMask) | ((dense & ~leftMask) << (12 - left));
    };
    T1w = sparsify(first);
    T2w = sparsify(second);
    usePathWorth = mode == 1;
    useSixWorth = mode == 2;
    const auto size = sparsify(all) + 1;
    vLo.assign(size, 0);
    fLo.assign(size, 0);
    vHi.assign(size, 100);
    fHi.assign(size, 100);
    for (Mask dense = 1; dense <= all; ++dense) {
      const Mask s = sparsify(dense);
      if (closure(s & -s, s) != s) continue;
      int c, local;
      const bool terminal = starCentre(s, c);
      if (terminal) local = worth(s);
      else if ((usePathWorth && certifiedPath(s)) || (useSixWorth && certifiedSix(s))) local = 3;
      else local = oneFanout(s) ? 1 : 2;
      int value = 0;
      while (geFree(s, value + 1)) {
        if (++value > 15) return 2;
      }
      std::cout << dense << ' ' << terminal << ' ' << local << ' ' << value << '\n';
    }
    std::cout << "end\n";
  }
  return std::cin.eof() ? 0 : 2;
}
