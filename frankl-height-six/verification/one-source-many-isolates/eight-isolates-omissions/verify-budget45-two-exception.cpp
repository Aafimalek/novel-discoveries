#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <iterator>
#include <vector>

enum Status { Undecided, Hole, Present };

static std::vector<int> layer(int size) {
    std::vector<int> result;
    for (unsigned trace = 0; trace < 256; ++trace)
        if (std::popcount(trace) == size)
            result.push_back(trace);
    return result;
}

struct Geometry {
    const std::vector<int> threes = layer(3);
    const std::vector<int> fours = layer(4);
    const std::vector<int> fives = layer(5);
    std::array<std::array<int, 4>, 70> below{};
    std::array<std::array<int, 4>, 70> above{};
    std::array<std::array<int, 5>, 56> extensions{};

    Geometry() {
        for (int i = 0; i < 70; ++i) {
            int down = 0, up = 0;
            for (int j = 0; j < 56; ++j) {
                if ((fours[i] & threes[j]) == threes[j])
                    below[i][down++] = j;
                if ((fives[j] & fours[i]) == fours[i])
                    above[i][up++] = j;
            }
            assert(down == 4 && up == 4);
        }
        for (int j = 0; j < 56; ++j) {
            int count = 0;
            for (int i = 0; i < 70; ++i)
                if ((fours[i] & threes[j]) == threes[j])
                    extensions[j][count++] = i;
            assert(count == 5);
        }
    }
};

struct Search {
    const Geometry& g;
    const int a;
    const int b_min;
    const int d_max;
    std::array<Status, 70> state{};
    std::array<bool, 56> exceptional{};
    std::array<int, 56> triple_holes{};
    std::array<int, 56> five_holes{};
    std::array<int, 56> five_present{};
    std::vector<int> trail;
    int holes = 0;
    std::uint64_t nodes = 0;

    Search(const Geometry& geometry, int a_count, int b_lower, int d_upper, int second)
        : g(geometry), a(a_count), b_min(b_lower), d_max(d_upper) {
        for (int j = 0; j < 56; ++j)
            exceptional[j] = g.threes[j] == 7 || g.threes[j] == second;
        for (int i = 0; i < 70; ++i)
            if ((g.fours[i] & 7) == 7 || (g.fours[i] & second) == second)
                set(i, Hole);
        for (int j = 0; j < 56; ++j)
            assert(exceptional[j] == (triple_holes[j] == 5));
    }

    void set(int i, Status decision) {
        assert(state[i] == Undecided);
        state[i] = decision;
        trail.push_back(i);
        if (decision == Hole) {
            ++holes;
            for (int j : g.below[i])
                ++triple_holes[j];
            for (int j : g.above[i])
                ++five_holes[j];
        } else {
            for (int j : g.above[i])
                ++five_present[j];
        }
    }

    bool add_hole(int i) {
        set(i, Hole);
        for (int j : g.below[i]) {
            if (exceptional[j])
                continue;
            if (triple_holes[j] == 5)
                return false;
            if (triple_holes[j] == 4)
                for (int sub : g.extensions[j])
                    if (state[sub] == Undecided)
                        set(sub, Present);
        }
        return true;
    }

    void restore(std::size_t previous) {
        while (trail.size() > previous) {
            const int i = trail.back();
            trail.pop_back();
            if (state[i] == Hole) {
                --holes;
                for (int j : g.below[i])
                    --triple_holes[j];
                for (int j : g.above[i])
                    --five_holes[j];
            } else {
                for (int j : g.above[i])
                    --five_present[j];
            }
            state[i] = Undecided;
        }
    }

    bool triple_bound(int remaining) const {
        // For any threshold h, the first h incidences of each of d_max chosen
        // triples contribute at most h*d_max. Above h, use every current incidence.
        for (int h = 1; h <= 5; ++h) {
            int upper = h * d_max + 4 * remaining;
            for (int degree : triple_holes)
                upper += std::max(0, degree - h);
            if (upper < 3 * a)
                return false;
        }
        return true;
    }

    bool visit() {
        ++nodes;
        const int remaining = a - holes;
        if (remaining < 0 || static_cast<int>(trail.size()) + remaining > 70)
            return false;

        std::array<int, 5> deficit_counts{};
        std::array<int, 56> five_weight{};
        for (int f = 0; f < 56; ++f) {
            int deficit = std::max(0, 4 - five_holes[f]);
            if (five_present[f] > 1 || deficit > remaining)
                continue;
            ++deficit_counts[deficit];
            if (deficit > 0)
                five_weight[f] = 5 - deficit + five_present[f];
        }

        int count = 0, needed_incidences = 0;
        for (int deficit = 0; deficit <= 4; ++deficit) {
            const int take = std::min(b_min - count, deficit_counts[deficit]);
            count += take;
            needed_incidences += take * deficit;
        }
        if (count != b_min || needed_incidences > 4 * remaining || !triple_bound(remaining))
            return false;
        if (remaining == 0)
            return true;

        int choice = -1, best_weight = -1;
        std::array<int, 5> incidence_counts{};
        for (int i = 0; i < 70; ++i) {
            if (state[i] != Undecided)
                continue;
            int weight = 0, incidences = 0;
            for (int f : g.above[i]) {
                weight += five_weight[f];
                incidences += five_weight[f] != 0;
            }
            ++incidence_counts[incidences];
            if (weight > best_weight) {
                choice = i;
                best_weight = weight;
            }
        }
        int optimistic = 0, available = remaining;
        for (int i = 4; i >= 0; --i) {
            int take = std::min(available, incidence_counts[i]);
            optimistic += i * take;
            available -= take;
        }
        if (needed_incidences > optimistic)
            return false;

        assert(choice >= 0);
        const std::size_t saved = trail.size();
        if (add_hole(choice) && visit())
            return true;
        restore(saved);
        set(choice, Present);
        if (visit())
            return true;
        restore(saved);
        return false;
    }
};

int main() {
    constexpr int budget = 45;
    constexpr std::array second_triples{56, 25, 11};
    const Geometry geometry;
    int checks = 0;
    for (int a = 14; a <= 19; ++a) {
        const int d_cap = 34 - a;
        for (int c = 0; c <= 1; ++c) {
            const int b_min = 12 - 2 * c;
            const int d_max = std::min(d_cap, budget - a - b_min - c);
            for (int second : second_triples) {
                Search search(geometry, a, b_min, d_max, second);
                const bool found = search.visit();
                std::cout << "(a,d_cap,c,intersection)=(" << a << ',' << d_cap << ',' << c
                          << ',' << std::popcount(static_cast<unsigned>(second & 7))
                          << "), b_min=" << b_min << ", d_max=" << d_max
                          << ", nodes=" << search.nodes << ", " << (found ? "OPEN" : "empty")
                          << std::endl;
                if (found) {
                    for (int i = 0; i < 70; ++i)
                        if (search.state[i] == Hole)
                            std::cout << ' ' << geometry.fours[i];
                    std::cout << std::endl;
                    return 1;
                }
                ++checks;
            }
        }
    }
    assert(checks == 36);
    std::cout << "All six two-exception groups empty in 36 independent case checks.\n";
}
