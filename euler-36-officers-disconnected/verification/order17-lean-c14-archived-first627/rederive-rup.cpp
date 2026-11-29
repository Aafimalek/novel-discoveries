// Construct a separate, deletion-free LRAT using the archived clause order.
#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Clause = std::vector<int>;

struct Dimacs {
    int variables;
    std::vector<Clause> clauses;
};

Dimacs read_dimacs(const char *path) {
    std::ifstream input(path);
    std::string p, kind;
    int variables, size;
    if (!(input >> p >> kind >> variables >> size) || p != "p" || kind != "cnf"
        || variables < 1 || size < 1) {
        throw std::runtime_error("invalid DIMACS header");
    }
    Dimacs result{variables, std::vector<Clause>(size)};
    for (auto &clause : result.clauses) {
        int literal;
        while (input >> literal && literal != 0) {
            if (literal < -variables || literal > variables)
                throw std::runtime_error("literal out of range");
            clause.push_back(literal);
        }
        if (!input)
            throw std::runtime_error("unterminated clause");
    }
    if (input >> p)
        throw std::runtime_error("trailing DIMACS content");
    return result;
}

int index_of(int literal) {
    return 2 * std::abs(literal) + (literal < 0);
}

class Propagator {
    std::vector<Clause> clauses_{{}}; // IDs start at one.
    std::vector<int> units_;
    std::vector<std::vector<int>> occurrences_;
    std::vector<int> sizes_{0};
    std::vector<int> value_;
    std::vector<int> reason_;

public:
    explicit Propagator(int variables)
        : occurrences_(2 * variables + 2), value_(variables + 1), reason_(variables + 1) {}

    int add(const Clause &clause) {
        const int id = static_cast<int>(clauses_.size());
        clauses_.push_back(clause);
        sizes_.push_back(static_cast<int>(clause.size()));
        if (clause.size() <= 1)
            units_.push_back(id);
        for (int literal : clause)
            occurrences_[index_of(literal)].push_back(id);
        return id;
    }

    bool contradiction(const Clause &target, std::vector<int> &hints) {
        std::fill(value_.begin(), value_.end(), 0);
        auto unseen = sizes_;
        std::vector<int> trail;
        hints.clear();

        auto value = [&](int literal) {
            return literal > 0 ? value_[literal] : -value_[-literal];
        };
        auto assign = [&](int literal, int reason) {
            const int variable = std::abs(literal);
            value_[variable] = literal > 0 ? 1 : -1;
            reason_[variable] = reason;
            trail.push_back(literal);
        };
        auto mark_dependencies = [&](int id, int conclusion, std::vector<bool> &needed) {
            for (int literal : clauses_[id]) {
                if (literal == conclusion)
                    continue;
                const int reason = reason_[std::abs(literal)];
                if (reason != 0)
                    needed[reason] = true;
            }
        };
        auto collect_hints = [&](int conflict) {
            std::vector<bool> needed(clauses_.size());
            hints.push_back(conflict);
            mark_dependencies(conflict, 0, needed);
            for (auto it = trail.rbegin(); it != trail.rend(); ++it) {
                const int reason = reason_[std::abs(*it)];
                if (!needed[reason])
                    continue;
                hints.push_back(reason);
                mark_dependencies(reason, *it, needed);
            }
            std::reverse(hints.begin(), hints.end());
        };
        auto check_unit = [&](int id) {
            int unknown = 0;
            for (int literal : clauses_[id]) {
                const int status = value(literal);
                if (status == 1)
                    return false;
                if (status == 0) {
                    if (unknown != 0)
                        return false;
                    unknown = literal;
                }
            }
            if (unknown == 0) {
                collect_hints(id);
                return true;
            }
            assign(unknown, id);
            return false;
        };
        for (int literal : target) {
            if (value(literal) == 1)
                throw std::runtime_error("tautological target");
            if (value(literal) == 0)
                assign(-literal, 0);
        }
        for (int id : units_) {
            if (check_unit(id))
                return true;
        }
        for (std::size_t i = 0; i < trail.size(); ++i) {
            for (int id : occurrences_[index_of(-trail[i])]) {
                if (--unseen[id] <= 1 && check_unit(id))
                    return true;
            }
        }
        return false;
    }
};

int main(int argc, char **argv) {
    try {
        if (argc != 4)
            throw std::runtime_error("usage: rederive-rup core.cnf learned.cnf separate.lrat");
        const auto core = read_dimacs(argv[1]);
        const auto learned = read_dimacs(argv[2]);
        if (core.variables != learned.variables || !learned.clauses.back().empty())
            throw std::runtime_error("incompatible inputs");
        Propagator database(core.variables);
        for (const auto &clause : core.clauses)
            database.add(clause);
        std::ofstream output(argv[3], std::ios::binary);
        if (!output)
            throw std::runtime_error("opening LRAT output failed");
        std::vector<int> hints;
        std::size_t rows = 0, total_hints = 0;
        for (const auto &target : learned.clauses) {
            const auto dense_slot = core.clauses.size() + rows;
            if (!database.contradiction(target, hints))
                throw std::runtime_error("no RUP conflict at dense slot " + std::to_string(dense_slot));
            const int id = database.add(target);
            output << id << ' ';
            for (int literal : target)
                output << literal << ' ';
            output << "0 ";
            for (int hint : hints)
                output << hint << ' ';
            output << "0\n";
            if (dense_slot == 9452)
                std::cout << "separate certificate dense slot 9452 ID " << id
                          << " uses " << hints.size() << " hints\n";
            ++rows;
            total_hints += hints.size();
        }
        if (!output.flush())
            throw std::runtime_error("writing LRAT output failed");
        std::cout << "RUP steps " << rows << ", hints " << total_hints << '\n';
    } catch (const std::exception &error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
