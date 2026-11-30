#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_set>
#include <vector>

namespace {
constexpr int max_size = 11;
using Masks = std::array<std::uint16_t, max_size>;
using Colors = std::array<int, max_size>;

struct Hash {
    std::size_t operator()(const Masks& masks) const noexcept {
        std::uint64_t state = 0x9e3779b97f4a7c15ULL;
        for (unsigned value : masks)
            state ^= value + 0x9e3779b97f4a7c15ULL + (state << 6) + (state >> 2);
        return state;
    }
};

Masks transpose(const Masks& down, int n) {
    Masks up{};
    for (int i = 0; i < n; ++i)
        for (unsigned left = down[i]; left; left &= left - 1)
            up[std::countr_zero(left)] |= 1U << i;
    return up;
}

std::uint64_t signature(unsigned mask, const Colors& colors) {
    std::array<int, max_size> counts{};
    for (unsigned left = mask; left; left &= left - 1)
        ++counts[colors[std::countr_zero(left)]];
    std::uint64_t code = 0;
    for (int color = 0; color < max_size; ++color)
        for (int k = 0; k < counts[color]; ++k)
            code = (code << 4) | (color + 1);
    return code << (4 * (max_size - std::popcount(mask)));
}

class Canonical {
    using Key = std::tuple<int, std::uint64_t, std::uint64_t>;
    const Masks& down;
    Masks up;
    int n;
    Masks best{};
    bool has_best = false;

    void search(Colors colors) {
        int cells = *std::max_element(colors.begin(), colors.begin() + n) + 1;
        for (;;) {
            std::array<Key, max_size> keys{};
            std::array<int, max_size> order{};
            for (int v = 0; v < n; ++v) {
                order[v] = v;
                keys[v] = {colors[v], signature(down[v], colors), signature(up[v], colors)};
            }
            std::sort(order.begin(), order.begin() + n, [&](int a, int b) {
                return keys[a] < keys[b];
            });
            int count = 1;
            colors[order[0]] = 0;
            for (int i = 1; i < n; ++i) {
                count += keys[order[i - 1]] != keys[order[i]];
                colors[order[i]] = count - 1;
            }
            if (count == cells)
                break;
            cells = count;
        }
        if (cells == n) {
            Masks labeled{};
            for (int v = 0; v < n; ++v)
                for (unsigned left = down[v]; left; left &= left - 1)
                    labeled[colors[v]] |= 1U << colors[std::countr_zero(left)];
            if (!has_best || labeled < best) {
                best = labeled;
                has_best = true;
            }
            return;
        }
        std::array<int, max_size> sizes{};
        for (int v = 0; v < n; ++v)
            ++sizes[colors[v]];
        const int split = std::distance(sizes.begin(), std::find_if(
            sizes.begin(), sizes.end(), [](int size) { return size > 1; }));
        for (int v = 0; v < n; ++v) {
            if (colors[v] != split)
                continue;
            // Equal strict downsets and upsets give a transposition automorphism.
            bool represented = false;
            for (int u = 0; u < v; ++u)
                represented |= colors[u] == split && down[u] == down[v] && up[u] == up[v];
            if (represented)
                continue;
            Colors child{};
            for (int u = 0; u < n; ++u) {
                const int color = colors[u];
                child[u] = color + (color > split || (color == split && u != v));
            }
            search(child);
        }
    }

public:
    Canonical(const Masks& rows, int size) : down(rows), up(transpose(rows, size)), n(size) {}

    Masks operator()() {
        search(Colors{});
        return best;
    }
};

std::vector<unsigned> antichain_triples(const Masks& down, int n) {
    Masks up = transpose(down, n);
    std::vector<unsigned> triples;
    for (int a = 0; a < n; ++a)
        for (int b = a + 1; b < n; ++b) {
            if ((down[a] | up[a]) & (1U << b))
                continue;
            const unsigned comparable = down[a] | down[b] | up[a] | up[b];
            for (int c = b + 1; c < n; ++c)
                if (!(comparable & (1U << c)))
                    triples.push_back((1U << a) | (1U << b) | (1U << c));
        }
    return triples;
}

template<class Yield>
void extend(const Masks& down, int m, Yield yield) {
    const auto triples = antichain_triples(down, m);
    const unsigned full = (1U << m) - 1;
    std::array<bool, 1 << max_size> seen{};
    seen[0] = true;
    std::vector<unsigned> ideals{0};
    for (std::size_t i = 0; i < ideals.size(); ++i) {
        const unsigned ideal = ideals[i];
        const unsigned outside = full ^ ideal;
        for (unsigned left = outside; left; left &= left - 1) {
            const int v = std::countr_zero(left);
            const unsigned next = ideal | (1U << v);
            if (!seen[next] && !(down[v] & outside)) {
                ideals.push_back(next);
                seen[next] = true;
            }
        }
        if (std::any_of(triples.begin(), triples.end(), [&](unsigned triple) {
                return (outside & triple) == triple;
            }))
            continue;
        auto rows = down;
        rows[m] = ideal;
        yield(Canonical(rows, m + 1)());
    }
}

void print(const Masks& masks, int n) {
    std::cout << n;
    for (int v = 0; v < n; ++v)
        std::cout << ' ' << masks[v];
    std::cout << '\n';
}
} // namespace

int main(int argc, char** argv) {
    try {
        if (argc != 3)
            throw std::invalid_argument("usage: generate-width-three FIRST LAST");
        const int first = std::stoi(argv[1]), last = std::stoi(argv[2]);
        if (first < 1 || last < first || last > max_size)
            throw std::invalid_argument("expected 1 <= FIRST <= LAST <= 11");
        std::ios::sync_with_stdio(false);
        std::vector<Masks> level(1);
        if (first == 1)
            print(level.front(), 1);
        std::cerr << "level 1 classes 1\n";
        for (int n = 2; n <= last; ++n) {
            std::vector<Masks> next;
            std::unordered_set<Masks, Hash> seen;
            for (const Masks& parent : level)
                extend(parent, n - 1, [&](const Masks& rows) {
                    if (!seen.insert(rows).second)
                        return;
                    if (n < last)
                        next.push_back(rows);
                    if (n >= first)
                        print(rows, n);
                });
            std::cerr << "level " << n << " classes " << seen.size() << '\n';
            level = std::move(next);
        }
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
