// Exact breadth-first search of the abstract Singer restriction game.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Mask = std::uint32_t;
constexpr int n = 24;
constexpr Mask full = (Mask(1) << n) - 1;

static Mask bit(int v) { return Mask(1) << v; }

static std::array<Mask, n> incidence() {
    std::array<Mask, n> graph{};
    int edges = 0;
    for (int p = 1; p <= 12; ++p) {
        for (int l = 1; l <= 12; ++l) {
            int d = (p - l + 13) % 13;
            if (d == 0 || d == 1 || d == 3 || d == 9) {
                graph[p - 1] |= bit(l + 11);
                graph[l + 11] |= bit(p - 1);
                ++edges;
            }
        }
    }
    assert(edges == 45);
    return graph;
}

static Mask main_component(Mask remaining, const std::array<Mask, n>& graph) {
    Mask best = 0;
    while (remaining) {
        Mask ahead = bit(std::countr_zero(remaining));
        Mask component = 0;
        while (ahead) {
            int v = std::countr_zero(ahead);
            ahead ^= bit(v);
            component |= bit(v);
            remaining ^= bit(v);
            ahead |= graph[v] & remaining;
        }
        if (std::popcount(component) > std::popcount(best))
            best = component;
    }
    return best;
}

static bool star(Mask remaining, const std::array<Mask, n>& graph) {
    for (Mask todo = remaining; todo;) {
        int v = std::countr_zero(todo);
        todo ^= bit(v);
        if ((graph[v] & remaining) == (remaining ^ bit(v)))
            return true;
    }
    return false;
}

int main(int argc, char** argv) {
    assert(argc == 2);
    const int cap = std::atoi(argv[1]);
    assert(cap >= 0 && cap < n);
    const auto graph = incidence();
    for (int v = 0; v < n; ++v) {
        assert(graph[v]);
        for (int w = v + 1; w < n; ++w)
            assert(std::popcount(graph[v] & graph[w]) <= 1);
    }
    assert(main_component(full, graph) == full);

    std::vector<unsigned char> seen(1u << n);
    std::vector<Mask> layer{full}, next;
    seen[full] = 1;
    for (int depth = 0; depth <= cap; ++depth) {
        int stars = 0, minimum = n;
        for (Mask state : layer) {
            minimum = std::min(minimum, std::popcount(state));
            stars += star(state, graph);
        }
        std::cout << depth << ' ' << layer.size() << ' ' << minimum << ' ' << stars << std::endl;
        if (stars || depth == cap)
            return 0;

        auto enqueue = [&](Mask state) {
            Mask keep = main_component(state, graph);
            assert(keep);
            if (!seen[keep]) {
                seen[keep] = 1;
                next.push_back(keep);
            }
        };
        for (Mask state : layer) {
            std::array<Mask, n> leaves{};
            for (Mask todo = state; todo;) {
                int v = std::countr_zero(todo);
                todo ^= bit(v);
                enqueue(state ^ bit(v));
                Mask neighbors = graph[v] & state;
                if (std::has_single_bit(neighbors))
                    leaves[std::countr_zero(neighbors)] |= bit(v);
            }
            for (Mask twins : leaves)
                if (std::popcount(twins) >= 2)
                    enqueue(state ^ twins);
        }
        layer.swap(next);
        next.clear();
    }
}
