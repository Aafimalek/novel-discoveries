#include <cstddef>
#include <cstdlib>
#include <utility>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

static std::size_t literal_index(int literal) {
    return static_cast<std::size_t>(2 * std::abs(literal) + (literal < 0));
}

class Formula {
    int variables;
    std::vector<int> literals;
    std::vector<std::size_t> starts{0};
    std::vector<std::vector<int>> occurrences;
    std::vector<int> units;

public:
    explicit Formula(std::istream& input) {
        std::string p, cnf, token;
        int clauses;
        if (!(input >> p >> cnf >> variables >> clauses) || p != "p" || cnf != "cnf" ||
            variables != 37365 || clauses != 474144)
            throw std::runtime_error("unexpected parent header");
        occurrences.resize(2 * (variables + 1));
        for (int row = 1; row <= clauses; ++row) {
            int x;
            for (;;) {
                if (!(input >> x) || x < -variables || x > variables)
                    throw std::runtime_error("truncated parent or invalid literal");
                if (x == 0)
                    break;
                literals.push_back(x);
                occurrences[literal_index(x)].push_back(row);
            }
            starts.push_back(literals.size());
            if (starts[row] - starts[row - 1] <= 1)
                units.push_back(row);
        }
        if (input >> token)
            throw std::runtime_error("trailing parent data");
    }

    struct Probe {
        std::size_t assigned;
        bool conflict;
        std::vector<int> hints;
    };

    Probe propagate(const std::vector<int>& assumptions) const {
        std::vector<signed char> marks(variables + 1, 0);
        std::vector<int> agenda;
        std::vector<int> hints;
        const auto value = [&](int literal) { return literal > 0 ? marks[literal] : -marks[-literal]; };
        const auto assign = [&](int literal, int row) {
            if (value(literal) != 0)
                throw std::runtime_error("invalid assignment in propagation");
            marks[std::abs(literal)] = literal > 0 ? 1 : -1;
            agenda.push_back(literal);
            hints.push_back(row);
        };
        const auto inspect = [&](int row) {
            int unset = 0;
            for (std::size_t i = starts[row - 1]; i < starts[row]; ++i) {
                const int literal = literals[i];
                if (value(literal) > 0)
                    return true;
                if (value(literal) == 0) {
                    if (unset)
                        return true;
                    unset = literal;
                }
            }
            if (unset) {
                assign(unset, row);
                return true;
            }
            hints.push_back(row);
            return false;
        };
        for (int row : units)
            if (!inspect(row))
                return {agenda.size(), true, std::move(hints)};

        for (std::size_t i = 0; i < assumptions.size(); ++i) {
            const int literal = assumptions[i];
            if (!literal || literal < -variables || literal > variables)
                throw std::runtime_error("invalid assumption");
            const int row = static_cast<int>(starts.size() + i);
            const int sign = value(literal);
            if (sign < 0) {
                hints.push_back(row);
                return {agenda.size(), true, std::move(hints)};
            }
            if (sign == 0)
                assign(literal, row);
        }
        for (std::size_t i = 0; i < agenda.size(); ++i)
            for (int row : occurrences[literal_index(-agenda[i])])
                if (!inspect(row))
                    return {agenda.size(), true, std::move(hints)};
        return {agenda.size(), false, {}};
    }
};

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "usage: global-unit-probe TARGET.cnf CUBES.txt\n";
        return 2;
    }
    std::ifstream parent(argv[1]), cubes(argv[2]);
    const Formula formula(parent);
    if (!cubes)
        throw std::runtime_error("cannot open cubes");
    for (std::string line; std::getline(cubes, line);) {
        std::istringstream row(line);
        std::string name, extra;
        if (!(row >> name))
            throw std::runtime_error("missing cube name");
        std::vector<int> assumptions;
        int literal;
        while (row >> literal && literal != 0)
            assumptions.push_back(literal);
        if (!row || literal != 0 || row >> extra)
            throw std::runtime_error("invalid cube record");
        const auto probe = formula.propagate(assumptions);
        std::cout << name << ' ' << probe.assigned << ' ' << (probe.conflict ? "rup" : "open");
        for (int id : probe.hints)
            std::cout << ' ' << id;
        std::cout << '\n';
    }
}
