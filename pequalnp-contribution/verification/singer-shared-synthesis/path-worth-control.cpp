#define main original_cli
#include "witness_check.cpp"
#undef main

int main() {
  Mask state = (1u << 6) - 1;
  for (int v = 0; v < 5; ++v) {
    adj[v] |= 1u << (v + 1);
    adj[v + 1] |= 1u << v;
  }
  T1w = 37; T2w = 5;
  assert(certifiedPath(state));
  T1w = 5; T2w = 37;
  assert(certifiedPath(state));
  T1w = 41; T2w = 40;
  assert(certifiedPath(state));
  T2w = 8;
  assert(!certifiedPath(state));
  T1w = 37; T2w = 5;
  adj[0] |= 32; adj[5] |= 1;
  assert(!certifiedPath(state));
  std::cout << "Path worth: original, swapped, reversed, missing overlap, and extra-edge controls passed.\n";
}
