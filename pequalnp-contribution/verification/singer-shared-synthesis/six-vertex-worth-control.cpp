#define main original_cli
#include "witness_check.cpp"
#undef main

int main() {
  constexpr unsigned six = 6;
  constexpr Mask state = (1u << six) - 1;
  unsigned graph;
  while (std::cin >> graph >> T1w >> T2w) {
    assert(graph < (1u << 15) && T1w <= state && T2w <= state);
    adj.fill(0);
    unsigned edge = 0;
    for (unsigned a = 0; a < six; ++a)
      for (unsigned b = a + 1; b < six; ++b, ++edge)
        if (graph & (1u << edge)) {
          adj[a] |= 1u << b;
          adj[b] |= 1u << a;
        }
    std::cout << certifiedSix(state) << '\n';
  }
  return std::cin.eof() ? 0 : 1;
}
