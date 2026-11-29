#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <functional>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

// A trace is a six-bit mask. A trace family is a 64-bit mask.
using Family = std::uint64_t;
using Permutation = std::array<int, 64>;
constexpr int full = 63;
constexpr Family member(int trace) { return Family{1} << trace; }

// Visit set-bit indices in ascending order, also for compressed masks.
template <class Action> void each_trace(Family family, const Action& action) {
    for (; family; family &= family - 1) {
        action(std::countr_zero(family));
    }
}

struct Cube {
    std::array<Family, 7> rank{};
    std::array<Family, 6> contains{};
    std::array<int, 6> single{};
    std::array<int, 15> pairs{};
    std::array<int, 20> triples{};
    std::array<int, 15> quads{};
    std::array<int, 64> pair_index{};
    std::array<int, 64> triple_index{};
    std::array<int, 64> quad_index{};
    std::array<unsigned, 15> triples_below{};
    std::array<std::array<std::array<Family, 256>, 8>, 64> union_image{};
    std::vector<Permutation> permutations;

    Cube() {
        for (int trace = 0; trace <= full; ++trace) {
            const int size = std::popcount(unsigned(trace));
            rank[size] |= member(trace);
            for (int i = 0; i < 6; ++i) {
                single[i] = 1 << i;
                if (trace & single[i]) contains[i] |= member(trace);
            }
            for (int block = 0; block < 8; ++block) {
                for (unsigned byte = 1; byte < 256; ++byte) {
                    const int next = 8 * block + std::countr_zero(byte);
                    union_image[trace][block][byte] =
                        union_image[trace][block][byte & (byte - 1)] | member(trace | next);
                }
            }
        }
        int index = 0;
        each_trace(rank[2], [&](int t) { pairs[index] = t; pair_index[t] = index++; });
        index = 0;
        each_trace(rank[3], [&](int t) { triples[index] = t; triple_index[t] = index++; });
        index = 0;
        each_trace(rank[4], [&](int t) { quads[index] = t; quad_index[t] = index++; });
        for (int q = 0; q < 15; ++q) {
            for (int t = 0; t < 20; ++t) {
                if ((triples[t] & quads[q]) == triples[t]) triples_below[q] |= 1U << t;
            }
        }
        std::array<int, 6> order{0, 1, 2, 3, 4, 5};
        do {
            Permutation p{};
            for (int t = 1; t <= full; ++t) {
                p[t] = p[t & (t - 1)] | (1 << order[std::countr_zero(unsigned(t))]);
            }
            permutations.push_back(p);
        } while (std::next_permutation(order.begin(), order.end()));
    }

    Family image(int trace, Family family) const {
        Family result = 0;
        for (int block = 0; family; ++block, family >>= 8) {
            result |= union_image[trace][block][family & 255];
        }
        return result;
    }

    int max_height_above(int trace, const std::array<int, 64>& height) const {
        int result = 0;
        each_trace(full ^ trace, [&](int i) {
            result = std::max(result, height[trace | single[i]]);
        });
        return result;
    }
};

const Cube cube;

struct Count {
    std::uint64_t closed = 0, no_low = 0, repair = 0, weighted = 0;
    std::uint64_t pair = 0, residual = 0, pair_orbits = 0, residual_orbits = 0;
};

class Census {
public:
    explicit Census(int omissions) : omissions(omissions) {}

    void run() {
        std::array<bool, 1 << 15> seen_quads{};
        for (unsigned quad_mask = 0; quad_mask < (1U << 15); ++quad_mask) {
            const int k = std::popcount(quad_mask);
            const int remaining = omissions - k;
            if (seen_quads[quad_mask] || remaining < k || remaining > 20) continue;

            Family quad_holes = 0;
            std::vector<unsigned> conditions;
            each_trace(quad_mask, [&](int q) {
                quad_holes |= member(cube.quads[q]);
                conditions.push_back(cube.triples_below[q]);
            });
            std::vector<const Permutation*> stabilizer;
            for (const auto& p : cube.permutations) {
                unsigned moved = 0;
                each_trace(quad_holes, [&](int q) { moved |= 1U << cube.quad_index[p[q]]; });
                seen_quads[moved] = true;
                if (moved == quad_mask) stabilizer.push_back(&p);
            }

            std::vector<bool> seen_triples(1U << 20);
            std::vector<std::array<unsigned, 20>> moved_triples(stabilizer.size());
            for (std::size_t i = 0; i < stabilizer.size(); ++i) {
                for (int j = 0; j < 20; ++j) {
                    moved_triples[i][j] = 1U << cube.triple_index[(*stabilizer[i])[cube.triples[j]]];
                }
            }
            auto check = [&](unsigned tri_mask) {
                if (seen_triples[tri_mask]) return;
                for (unsigned condition : conditions) {
                    if (std::popcount(tri_mask & condition) < 3) return;
                }

                Family holes = quad_holes;
                each_trace(tri_mask, [&](int t) { holes |= member(cube.triples[t]); });
                std::vector<const Permutation*> automorphisms;
                for (std::size_t i = 0; i < stabilizer.size(); ++i) {
                    unsigned moved = 0;
                    each_trace(tri_mask, [&](int t) { moved |= moved_triples[i][t]; });
                    seen_triples[moved] = true;
                    if (moved == tri_mask) automorphisms.push_back(stabilizer[i]);
                }
                ++patterns[k];
                check_lows(holes, automorphisms);
            };
            auto select_triples = [&](auto&& self, int next, int left, unsigned chosen) -> void {
                if (!left) {
                    check(chosen);
                    return;
                }
                for (int t = next; t <= 20 - left; ++t) {
                    self(self, t + 1, left - 1, chosen | (1U << t));
                }
            };
            select_triples(select_triples, 0, remaining, 0);
        }
        std::cout << "{\"omissions\":" << omissions << ",\"types\":[";
        for (int i = 0; i <= std::min(15, omissions / 2); ++i) {
            if (i) std::cout << ',';
            std::cout << patterns[i];
        }
        std::cout << "],\"total\":{\"closed\":" << count.closed
                  << ",\"noLow\":" << count.no_low << ",\"repair\":" << count.repair
                  << ",\"weighted\":" << count.weighted << ",\"pair\":" << count.pair
                  << ",\"residual\":" << count.residual << "},\"orbits\":{\"pair\":"
                  << count.pair_orbits << ",\"residual\":" << count.residual_orbits << "}}\n"
                  << std::flush;
        if (count.closed != count.no_low + count.repair + count.weighted +
                            count.pair + count.residual) {
            throw std::logic_error("census law failed");
        }
    }

private:
    const int omissions;
    std::array<std::uint64_t, 16> patterns{};
    Count count;

    void check_lows(Family holes, const std::vector<const Permutation*>& automorphisms) {
        const Family high = (cube.rank[3] | cube.rank[4] | cube.rank[5] | cube.rank[6]) & ~holes;
        const Family candidates = ~holes & ~member(0);
        std::array<Family, 64> incompatible{};
        bool impossible = false;
        Family banned = 0;
        each_trace(candidates, [&](int a) {
            each_trace(candidates & ~(member(a) - 1) & ~member(a), [&](int b) {
                if (!(holes & member(a | b))) return;
                const Family vars = (member(a) | member(b)) & ~high;
                if (!vars) impossible = true;
                else if (std::has_single_bit(vars)) banned |= vars;
                else { incompatible[a] |= member(b); incompatible[b] |= member(a); }
            });
        });
        if (impossible) return;

        std::array<int, 64> high_heights{};
        for (int t = full; t >= 0; --t) {
            high_heights[t] = bool(high & member(t)) + cube.max_height_above(t, high_heights);
        }
        Family high_safe = 0;
        for (int t = 0; t <= full; ++t) {
            if ((cube.image(t, high) & ~high) == 0) high_safe |= member(t);
        }
        for (int singles = 0; singles <= full; ++singles) {
            Family required = 0, unavailable = banned;
            for (int t : cube.pairs) {
                if ((t & singles) == t) required |= member(t);
            }
            each_trace(singles, [&](int i) { required |= member(cube.single[i]); });
            each_trace(required, [&](int t) { unavailable |= incompatible[t]; });
            if (required & unavailable) continue;
            auto visit = [&](auto&& self, Family available, Family low) -> void {
                if (!available) {
                    check_profile(high, low, high_safe, high_heights, holes, automorphisms);
                    return;
                }
                const int t = std::countr_zero(available);
                available &= available - 1;
                self(self, available, low);
                self(self, available & ~incompatible[t], low | member(t));
            };
            visit(visit, cube.rank[2] & ~required & ~unavailable, required);
        }
    }

    void check_profile(Family high, Family low, Family high_safe,
                       const std::array<int, 64>& high_heights, Family holes,
                       const std::vector<const Permutation*>& automorphisms) {
        auto h = high_heights;
        each_trace(low & cube.rank[2], [&](int t) { ++h[t]; });
        for (int t : cube.single) h[t] = bool(low & member(t)) + cube.max_height_above(t, h);
        const int empty_base = cube.max_height_above(0, h);
        const Family nonempty_profile = high | low;

        const int max_empty = empty_base < 6 ? 1 : 0;
        for (int empty = 0; empty <= max_empty; ++empty) {
            h[0] = empty_base + empty;
            const Family profile = nonempty_profile | Family(empty);
            ++count.closed;
            std::array<int, 6> d{};
            for (int i = 0; i < 6; ++i) {
                d[i] = std::popcount(profile) - 2 * std::popcount(profile & cube.contains[i]);
            }
            auto ordered = d;
            std::sort(ordered.begin(), ordered.end(), std::greater<int>());
            if (ordered[0] <= 0) { ++count.no_low; continue; }
            if (ordered[0] + ordered[1] <= 0) { ++count.repair; continue; }
            Family safe = 0;
            each_trace(high_safe, [&](int t) {
                if ((cube.image(t, low | Family(empty)) & ~profile) == 0) safe |= member(t);
            });
            if (weighted_cut(safe, h, d)) { ++count.weighted; continue; }
            const bool eliminated = pair_cut(safe, h, d);
            const bool canonical = std::all_of(automorphisms.begin(), automorphisms.end(),
                [&](const Permutation* p) {
                    Family moved = 0;
                    each_trace(low, [&](int t) { moved |= member((*p)[t]); });
                    return moved >= low;
                });
            if (eliminated) {
                ++count.pair;
                count.pair_orbits += canonical;
            } else {
                ++count.residual;
                if (canonical) {
                    ++count.residual_orbits;
                    std::cout << "residual omissions=" << omissions
                              << " holes=" << holes << " profile=" << profile << '\n';
                }
            }
        }
    }

    static bool weighted_cut(Family safe, const std::array<int, 64>& h,
                             const std::array<int, 6>& d) {
        for (int j = 0; j <= full; ++j) {
            const int size = std::popcount(unsigned(j));
            if (size < 4) continue;
            int e = 0, a = 0, bound = 0;
            bool valid = true;
            each_trace(safe, [&](int t) {
                const int w = size - 2 * std::popcount(unsigned(j & t));
                if (w <= 0 || h[t] >= 6) return;
                if (h[t] == 5) a += w;
                else if (h[t] == 4) e += w;
                else valid = false;
            });
            each_trace(j, [&](int i) { bound += d[i]; });
            if (valid && e <= size && 7 * (size - e) - a > bound) return true;
        }
        return false;
    }

    static bool pair_cut(Family safe, const std::array<int, 64>& h,
                         const std::array<int, 6>& d) {
        for (int i = 0; i < 6; ++i) {
            for (int j = i + 1; j < 6; ++j) {
                if (d[i] + d[j] >= 0) continue;
                int u = 0;
                const Family avoiding = safe & ~(cube.contains[i] | cube.contains[j]);
                each_trace(avoiding, [&](int t) { u |= t; });
                if (h[u] >= 4 && -(d[i] + d[j]) > 2 * std::popcount(unsigned(u))) return true;
            }
        }
        return false;
    }
};

int main(int argc, char** argv) {
    if (argc < 2) throw std::invalid_argument("usage: replay <omission count>...");
    for (int i = 1; i < argc; ++i) {
        const int n = std::stoi(argv[i]);
        if (n < 0 || n > 35) throw std::invalid_argument("omission count must be between 0 and 35");
        Census(n).run();
    }
}
