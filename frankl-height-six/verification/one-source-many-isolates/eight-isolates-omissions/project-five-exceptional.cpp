#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = __uint128_t;

static std::vector<int> sets_at_rank(int rank) {
    std::vector<int> sets;
    for (unsigned mask = 0; mask < 256; ++mask)
        if (std::popcount(mask) == rank)
            sets.push_back(static_cast<int>(mask));
    return sets;
}

static bool contains(int set, int subset) { return (set & subset) == subset; }
static Mask bit(int index) { return Mask{1} << index; }

static int cardinality(Mask mask) {
    return std::popcount(static_cast<uint64_t>(mask)) +
           std::popcount(static_cast<uint64_t>(mask >> 64));
}

static std::string decimal(Mask mask) {
    std::string result;
    do {
        result.push_back(static_cast<char>('0' + mask % 10));
        mask /= 10;
    } while (mask);
    std::reverse(result.begin(), result.end());
    return result;
}

static void print_list(const std::vector<int>& items) {
    std::cout << '[';
    for (std::size_t i = 0; i < items.size(); ++i)
        std::cout << (i ? "," : "") << items[i];
    std::cout << ']';
}

struct Projection {
    int budget;
    int count_fours;
    int triple_cap;
    const std::vector<int> triples = sets_at_rank(3);
    const std::vector<int> fours = sets_at_rank(4);
    const std::vector<int> fives = sets_at_rank(5);
    const std::vector<int> pairs = sets_at_rank(2);
    std::array<Mask, 56> shadow{};
    std::array<Mask, 28> stars{};
    std::array<std::array<int, 4>, 70> incident{};
    std::array<std::array<int, 4>, 70> five_extensions{};
    std::array<int, 56> degree{};
    std::array<int, 56> five_degree{};
    std::array<int, 6> histogram{};
    std::vector<int> extra;
    std::set<Mask> output_masks;
    uint64_t viable_visits = 0;
    uint64_t stars_removed = 0;
    uint64_t rows = 0;

    Projection(int total, int fours_count)
        : budget(total), count_fours(fours_count), triple_cap(total - fours_count) {
        for (int i = 0; i < 70; ++i) {
            int n = 0;
            for (int j = 0; j < 56; ++j) {
                if (contains(fours[i], triples[j])) {
                    shadow[j] |= bit(i);
                    incident[i][n++] = j;
                }
            }
            n = 0;
            for (int j = 0; j < 56; ++j)
                if (contains(fives[j], fours[i]))
                    five_extensions[i][n++] = j;
            for (int j = 0; j < 28; ++j)
                if (contains(fours[i], pairs[j]))
                    stars[j] |= bit(i);
        }
    }

    void collect_bases(int start, int left, Mask mask, std::set<Mask>& bases) const {
        if (left == 0) {
            bases.insert(mask);
            return;
        }
        for (int j = start; j <= 56 - left; ++j) {
            const Mask next = mask | shadow[j];
            if (cardinality(next) <= count_fours)
                collect_bases(j + 1, left - 1, next, bases);
        }
    }

    std::set<Mask> base_representatives() const {
        std::set<Mask> bases;
        collect_bases(1, 4, shadow[0], bases);
        std::vector<std::array<int, 70>> maps;
        std::array<int, 3> inner{0, 1, 2};
        do {
            std::array<int, 5> outer{3, 4, 5, 6, 7};
            do {
                std::array<int, 70> image{};
                for (int i = 0; i < 70; ++i) {
                    int permuted = 0;
                    for (int j = 0; j < 8; ++j)
                        if (fours[i] & (1 << j))
                            permuted |= 1 << (j < 3 ? inner[j] : outer[j - 3]);
                    image[i] = static_cast<int>(std::lower_bound(fours.begin(), fours.end(), permuted)
                                               - fours.begin());
                }
                maps.push_back(image);
            } while (std::next_permutation(outer.begin(), outer.end()));
        } while (std::next_permutation(inner.begin(), inner.end()));

        std::set<Mask> representatives;
        while (!bases.empty()) {
            const Mask first = *bases.begin();
            representatives.insert(first);
            std::vector<int> indices;
            for (int i = 0; i < 70; ++i)
                if (first & bit(i))
                    indices.push_back(i);
            for (const auto& map : maps) {
                Mask remapped = 0;
                for (int i : indices)
                    remapped |= bit(map[i]);
                bases.erase(remapped);
            }
        }
        return representatives;
    }

    void update_four(int index, int difference) {
        for (int j : incident[index]) {
            --histogram[degree[j]];
            degree[j] += difference;
            ++histogram[degree[j]];
        }
        for (int j : five_extensions[index])
            five_degree[j] += difference;
    }

    int minimum_missing_triples() const {
        int left = 3 * count_fours;
        int used = 0;
        for (int d = 5; d > 0 && left > 0; --d) {
            const int take = std::min(histogram[d], (left + d - 1) / d);
            used += take;
            left -= take * d;
        }
        if (left > 0)
            throw std::runtime_error("invalid total incidence");
        return used;
    }

    static int max_repeat(const std::vector<int>& exceptional,
                          const std::vector<int>& possible_fives, bool four_holes_can_block) {
        const int n = static_cast<int>(exceptional.size());
        if (n >= 31)
            throw std::runtime_error("exceptional triple mask overflow");
        std::vector<unsigned> allowed(n, 0);
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                const int join = exceptional[i] | exceptional[j];
                const bool four_join = std::popcount(static_cast<unsigned>(join)) == 4;
                const auto count = std::count_if(possible_fives.begin(), possible_fives.end(),
                                                 [join](int five) { return contains(five, join); });
                if (!four_join || (four_holes_can_block && count == 4))
                    allowed[i] |= 1U << j;
            }
        }
        const auto clique = [&](auto&& self, unsigned options) -> int {
            if (options == 0)
                return 0;
            const int vertex = std::countr_zero(options);
            const unsigned rest = options & (options - 1);
            return std::max(self(self, rest), 1 + self(self, rest & allowed[vertex]));
        };
        return clique(clique, (1U << n) - 1);
    }

    void score(Mask mask) {
        ++viable_visits;
        if (std::any_of(stars.begin(), stars.end(), [mask](Mask star) { return (mask & star) == star; })) {
            ++stars_removed;
            return;
        }
        const int minimum = minimum_missing_triples();
        const int exceptional_count = histogram[5];
        std::vector<int> exceptional;
        std::vector<int> possible_fives;
        for (int i = 0; i < 56; ++i) {
            if (degree[i] == 5)
                exceptional.push_back(triples[i]);
            if (five_degree[i] >= 4)
                possible_fives.push_back(fives[i]);
        }
        const int alpha_small = max_repeat(exceptional, possible_fives, false);
        const int alpha_large = max_repeat(exceptional, possible_fives, true);
        bool recorded = false;
        for (int c = 0; c <= 1; ++c) {
            const int d = std::max(minimum, 10 * c);
            const int max_b = std::min(static_cast<int>(possible_fives.size()), budget - count_fours - d - c);
            for (int b = 5 * c; b <= max_b; ++b) {
                const int alpha = b < 4 ? alpha_small : alpha_large;
                const int margin = 40 - 6 * alpha - 2 * exceptional_count - 2 * b - 4 * c;
                if (alpha <= 4 && margin > 0)
                    continue;
                if (!recorded) {
                    if (!output_masks.insert(mask).second)
                        return;
                    recorded = true;
                }
                std::cout << (rows++ ? ",\n" : "\n")
                          << "{\"t\":5,\"a\":" << count_fours << ",\"d\":" << d << ",\"b\":" << b
                          << ",\"c\":" << c << ",\"alpha\":" << alpha << ",\"raw\":\"" << decimal(mask)
                          << "\",\"exceptional\":";
                print_list(exceptional);
                std::cout << ",\"possibleFives\":";
                print_list(possible_fives);
                std::cout << ",\"margin\":" << margin << '}';
            }
        }
    }

    void visit(int start, int left, Mask mask) {
        int sum = 0;
        int remaining = triple_cap;
        for (int value = 5; value > 0 && remaining > 0; --value) {
            const int take = std::min(remaining, histogram[value]);
            sum += value * take;
            remaining -= take;
        }
        if (sum + 4 * left < 3 * count_fours)
            return;
        if (left == 0) {
            score(mask);
            return;
        }
        for (int j = start; j <= static_cast<int>(extra.size()) - left; ++j) {
            const int i = extra[j];
            update_four(i, 1);
            visit(j + 1, left - 1, mask | bit(i));
            update_four(i, -1);
        }
    }

    void run() {
        const auto bases = base_representatives();
        std::cout << '[';
        for (const Mask base : bases) {
            extra.clear();
            degree.fill(0);
            five_degree.fill(0);
            histogram.fill(0);
            histogram[0] = 56;
            for (int i = 0; i < 70; ++i) {
                if (base & bit(i))
                    update_four(i, 1);
                else
                    extra.push_back(i);
            }
            visit(0, count_fours - cardinality(base), base);
        }
        std::cout << "]\n";
        std::cerr << "bases=" << bases.size() << " viable_visits=" << viable_visits
                  << " star_visits=" << stars_removed << " open_masks=" << output_masks.size()
                  << " projected_rows=" << rows << '\n';
    }
};

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "usage: project-five-exceptional BUDGET MISSING_FOURS\n";
        return 2;
    }
    const int budget = std::stoi(argv[1]);
    const int fours = std::stoi(argv[2]);
    if (budget < 40 || budget > 42 || fours < 15 || fours + (3 * fours + 4) / 5 > budget)
        return 2;
    Projection(budget, fours).run();
}
