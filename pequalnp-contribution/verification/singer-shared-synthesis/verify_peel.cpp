// Independent depth-limited recursion for the Singer restriction game.
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Mask = std::uint32_t;
constexpr int n = 24;
constexpr Mask full = (1u << n) - 1;
std::array<Mask, n> relation{};
std::vector<int8_t> refuted(1u << n, -1);

static Mask restrict_to_component(Mask active) {
    Mask best = 0;
    while (active != 0) {
        Mask component = active & -active;
        for (;;) {
            Mask grown = component;
            for (int i = 0; i < n; ++i)
                if ((component >> i) & 1)
                    grown |= relation[i] & active;
            if (grown == component)
                break;
            component = grown;
        }
        if (__builtin_popcount(component) > __builtin_popcount(best))
            best = component;
        active &= ~component;
    }
    return best;
}

static bool reaches_star(Mask state, int remaining) {
    if (refuted[state] >= remaining)
        return false;
    std::array<Mask, n> leaves{};
    const int largest = __builtin_popcount(state) - 1;
    for (int i = 0; i < n; ++i) {
        if (!((state >> i) & 1))
            continue;
        Mask row = relation[i] & state;
        int degree = __builtin_popcount(row);
        if (degree == largest)
            return true;
        if (degree == 1)
            leaves[__builtin_ctz(row)] |= 1u << i;
    }
    if (remaining > 0) {
        for (Mask group : leaves)
            if (__builtin_popcount(group) > 1 &&
                reaches_star(restrict_to_component(state & ~group), remaining - 1))
                return true;
        for (int i = n - 1; i >= 0; --i)
            if (((state >> i) & 1) &&
                reaches_star(restrict_to_component(state & ~(1u << i)), remaining - 1))
                return true;
    }
    refuted[state] = remaining;
    return false;
}

int main(int argc, char** argv) {
    assert(argc == 2);
    const int cap = std::atoi(argv[1]);
    assert(cap >= 0 && cap < n);
    unsigned edge_mask;
    int count = 0;
    while (std::cin >> edge_mask) {
        assert(__builtin_popcount(edge_mask) == 2 && !(edge_mask & ((1u << 13) | 1u)));
        int a = __builtin_ctz(edge_mask);
        int b = __builtin_ctz(edge_mask & (edge_mask - 1));
        assert(1 <= a && a <= 12 && 14 <= b && b <= 25);
        --a;
        b -= 2;
        assert(!(relation[a] & (1u << b)));
        relation[a] |= 1u << b;
        relation[b] |= 1u << a;
        ++count;
    }
    assert(count == 45 && restrict_to_component(full) == full);
    std::cout << "budget " << cap << ", star reachable " << reaches_star(full, cap) << '\n';
}
