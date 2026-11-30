#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Table = std::uint64_t;
using Tokens = std::vector<Table>;
constexpr unsigned vertices = 6;
constexpr unsigned subsets = 1u << vertices;
constexpr unsigned full = subsets - 1;

static std::array<Table, vertices> variables() {
    std::array<Table, vertices> result{};
    for (unsigned assignment = 0; assignment < subsets; ++assignment)
        for (unsigned i = 0; i < vertices; ++i)
            if (assignment & (1u << i))
                result[i] |= Table{1} << assignment;
    return result;
}

const auto variable = variables();

static void split(const Tokens& input, unsigned mask, Tokens& left, Tokens& right) {
    for (unsigned i = 0; i < input.size(); ++i)
        (mask & (1u << i) ? left : right).push_back(input[i]);
}

class ReadOnce {
    std::map<Tokens, Tokens> cache;

public:
    const Tokens& tables(Tokens input) {
        std::sort(input.begin(), input.end());
        auto [it, fresh] = cache.try_emplace(input);
        if (!fresh)
            return it->second;
        if (input.size() == 1) {
            it->second = input;
            return it->second;
        }
        std::set<Table> values;
        for (unsigned mask = 1; mask + 1 < (1u << input.size()); mask += 2) {
            Tokens left, right;
            split(input, mask, left, right);
            for (Table a : tables(left))
                for (Table b : tables(right)) {
                    values.insert(a & b);
                    values.insert(a | b);
                }
        }
        it->second.assign(values.begin(), values.end());
        return it->second;
    }
};

static Tokens direct(unsigned mask) {
    Tokens output;
    for (unsigned i = 0; i < vertices; ++i)
        if (mask & (1u << i))
            output.push_back(variable[i]);
    return output;
}

static Table signal(unsigned mask) {
    Table output = 0;
    for (Table v : direct(mask))
        output |= v;
    return output;
}

class GraphCircuits {
    ReadOnce& read_once;
    Table positive = 0;
    Table graph_rows = 1;
    std::array<unsigned, vertices> neighbours{};
    std::set<std::pair<Table, Table>> outputs;

    void matching(Table left, Table right) {
        if (((left & right) & graph_rows) == positive)
            outputs.emplace(std::min(left, right), std::max(left, right));
    }

    void root(const Tokens& input) {
        for (unsigned mask = 1; mask + 1 < (1u << input.size()); mask += 2) {
            Tokens left, right;
            split(input, mask, left, right);
            const auto& a_tables = read_once.tables(left);
            const auto& b_tables = read_once.tables(right);
            for (Table a : a_tables) {
                if ((a & positive) != positive)
                    continue;
                for (Table b : b_tables)
                    matching(a, b);
            }
        }
    }

    void merged(const Tokens& input) {
        for (Table value : read_once.tables(input))
            matching(value, value);
    }

    std::vector<unsigned> twin_supports() const {
        std::vector<unsigned> result;
        for (unsigned mask = 1; mask < full; ++mask) {
            unsigned first = std::countr_zero(mask);
            bool twins = true;
            for (unsigned i = first + 1; i < vertices; ++i)
                if ((mask & (1u << i)) && neighbours[i] != neighbours[first])
                    twins = false;
            if (twins)
                result.push_back(mask);
        }
        return result;
    }

public:
    GraphCircuits(unsigned graph, ReadOnce& tables) : read_once(tables) {
        unsigned index = 0;
        for (unsigned i = 0; i < vertices; ++i) {
            graph_rows |= Table{1} << (1u << i);
            for (unsigned j = i + 1; j < vertices; ++j, ++index) {
                const Table row = Table{1} << ((1u << i) | (1u << j));
                graph_rows |= row;
                if ((graph >> index) & 1) {
                    positive |= row;
                    neighbours[i] |= 1u << j;
                    neighbours[j] |= 1u << i;
                }
            }
        }
        unsigned reached = 1;
        for (unsigned round = 0; round < vertices; ++round)
            for (unsigned i = 0; i < vertices; ++i)
                if ((reached >> i) & 1)
                    reached |= neighbours[i];
        if (reached != full)
            throw std::runtime_error("formula census requires a connected graph");
        const auto base = direct(full);
        root(base);
        merged(base);
        const auto supports = twin_supports();
        for (unsigned first : supports) {
            const unsigned rest = full ^ first;
            const Table h = signal(first);
            auto extra = direct(rest);
            extra.insert(extra.end(), {h, h});
            root(extra);
            merged(extra);
            extra.push_back(h);
            root(extra);
            for (unsigned second : supports) {
                if (second <= first || (second & first))
                    continue;
                auto remaining = direct(rest ^ second);
                const Table j = signal(second);
                remaining.insert(remaining.end(), {h, h, j, j});
                root(remaining);
            }
            for (unsigned second = rest; second; second = (second - 1) & rest) {
                auto writer = direct(second);
                writer.push_back(h);
                auto remaining = direct(rest ^ second);
                remaining.insert(remaining.end(), {h, 0, 0});
                for (Table j : read_once.tables(writer)) {
                    remaining[remaining.size() - 2] = j;
                    remaining.back() = j;
                    root(remaining);
                }
            }
        }
    }

    std::size_t size() const { return outputs.size(); }

    void print_tables() const {
        for (const auto& [a, b] : outputs)
            std::cout << a << ' ' << b << '\n';
    }

    // The two outputs can be exchanged because the only distinguished
    // constraints are the opposite rejections of the two witness rows.
    bool feasible(Table negative, unsigned w1, unsigned w2) const {
        const Table first = Table{1} << w1;
        const Table second = Table{1} << w2;
        for (const auto& [a, b] : outputs)
            if (!(a & b & negative) &&
                ((!(a & first) && !(b & second)) || (!(a & second) && !(b & first))))
                return true;
        return false;
    }
};

int main(int argc, char** argv) {
    ReadOnce tables;
    if (argc == 2) {
        const unsigned long graph = std::stoul(argv[1]);
        if (graph >= (1u << 15))
            throw std::runtime_error("invalid six-vertex graph");
        GraphCircuits(static_cast<unsigned>(graph), tables).print_tables();
        return 0;
    }
    if (argc != 1)
        throw std::runtime_error("usage: six_vertex_tables [GRAPH]");
    std::map<unsigned, GraphCircuits> graphs;
    unsigned graph, first, second;
    Table negative;
    while (std::cin >> graph >> negative >> first >> second) {
        if (graph >= (1u << 15) || first >= subsets || second >= subsets)
            throw std::runtime_error("invalid six-vertex input");
        const auto& value = graphs.try_emplace(graph, graph, tables).first->second;
        std::cout << graph << ' ' << value.size() << ' '
                  << value.feasible(0, first, second) << ' '
                  << value.feasible(negative, first, second) << '\n';
    }
    if (!std::cin.eof())
        throw std::runtime_error("invalid input row");
}
