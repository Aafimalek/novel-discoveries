#!/usr/bin/env python3
"""Exact shared-circuit gate encoding for one normalized Singer witness pair."""
import argparse
from collections import deque
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
WIRE_COUNT = 26


def problem(orbit):
    points = tuple(range(13))
    lines = tuple(sum(1 << ((i + k) % 13) for k in (0, 1, 3, 9)) for i in points)
    quadrangles = sorted(
        sum(1 << p for p in subset)
        for subset in combinations(points, 4)
        if all(sum(bool(line & (1 << p)) for p in subset) <= 2 for line in lines)
    )
    reduced = {
        Q: (Q & ~1) | sum(1 << (13 + j) for j in points[1:] if not Q & lines[j])
        for Q in quadrangles
    }
    assert len(reduced) == 234
    assert all(a & b != a for a, b in product(reduced.values(), repeat=2) if a != b)
    assert len(set(reduced.values())) == len(reduced)
    positive = {
        (1 << p) | (1 << (13 + j))
        for p, j in product(points[1:], repeat=2) if (1 << p) & lines[j]
    }
    assert len(positive) == 45
    assert all(not any(q & p == p for q in reduced.values()) for p in positive)
    adj = [set() for _ in range(WIRE_COUNT)]
    for p in positive:
        a, b = tuple(j for j in range(WIRE_COUNT) if p >> j & 1)
        adj[a].add(b)
        adj[b].add(a)
    active = set(range(WIRE_COUNT)) - {0, 13}
    reached = {1}
    todo = deque(reached)
    while todo:
        v = todo.popleft()
        new = adj[v] - reached
        reached.update(new)
        todo.extend(new)
    assert reached == active
    assert all(any(q >> v & 1 for q in reduced.values()) for v in active)
    cross_false = (1 << 1) | (1 << 15)
    assert cross_false not in positive and any(q & cross_false == cross_false for q in reduced.values())

    path = HERE.parent / "singer-witness-orbits/witness-orbits.json"
    data = json.loads(path.read_bytes())
    assert len(data["pairs"]) == 318
    first, second = data["pairs"][orbit]["pair"]
    return sorted(positive), list(reduced.values()), (reduced[first], reduced[second]), (first, second)


class Encoding:
    def __init__(self, gates, inputs):
        self.gates = gates
        self.inputs = inputs
        self.nvars = 0
        self.ops = self.allocate(gates)
        self.select = [(self.allocate(WIRE_COUNT + i), self.allocate(WIRE_COUNT + i))
                       for i in range(gates)]
        self.outputs = [self.allocate(WIRE_COUNT + gates) for _ in range(2)]
        self.matrices = [
            (self.allocate(WIRE_COUNT + gates), [self.allocate(2) for _ in range(gates)], self.allocate(2))
            for _ in inputs
        ]

    def allocate(self, count):
        variables = list(range(self.nvars + 1, self.nvars + count + 1))
        self.nvars += count
        return variables

    def clauses(self, positive, chosen):
        def one(variables):
            yield tuple(variables)
            yield from ((-a, -b) for a, b in combinations(variables, 2))

        def mux(selectors, wires, target):
            for sel, src in zip(selectors, wires):
                yield -sel, -src, target
                yield -sel, src, -target

        for left, right in self.select:
            yield from one(left)
            yield from one(right)
            for i, sel in enumerate(left):
                yield from ((-sel, -earlier) for earlier in right[:i])
        for out in self.outputs:
            yield from one(out)
        for row, (wires, parents, out) in zip(self.inputs, self.matrices):
            for i in range(WIRE_COUNT):
                yield (wires[i] if row >> i & 1 else -wires[i],)
            for i, ((a, b), op, (sel_a, sel_b)) in enumerate(zip(parents, self.ops, self.select)):
                v = wires[WIRE_COUNT + i]
                yield from mux(sel_a, wires, a)
                yield from mux(sel_b, wires, b)
                # op is true for AND, false for OR.
                yield -op, -a, -b, v
                yield -op, a, -v
                yield -op, b, -v
                yield op, a, b, -v
                yield op, -a, v
                yield op, -b, v
            for out_select, out_val in zip(self.outputs, out):
                yield from mux(out_select, wires, out_val)
            if row in positive:
                yield (out[0],)
                yield (out[1],)
            else:
                yield -out[0], -out[1]
            for i, witness in enumerate(chosen):
                if row == witness:
                    yield (out[i],)
                    yield (-out[1 - i],)

    def assignment(self, gates, output):
        assert len(gates) == self.gates
        truths = set()
        for (op, a, b), opvar, (left, right) in zip(gates, self.ops, self.select):
            assert a <= b
            truths.update((left[a], right[b]))
            if op:
                truths.add(opvar)
        truths.update(s[v] for s, v in zip(self.outputs, output))
        for row, (wires, parents, out) in zip(self.inputs, self.matrices):
            values = [bool(row >> i & 1) for i in range(WIRE_COUNT)]
            for (op, i, j), (a, b) in zip(gates, parents):
                x, y = values[i], values[j]
                if x:
                    truths.add(a)
                if y:
                    truths.add(b)
                values.append((x and y) if op else (x or y))
            truths.update(v for v, val in zip(wires, values) if val)
            truths.update(o for o, v in zip(out, output) if values[v])
        return truths


def reference_circuit(positive, chosen):
    gates = []

    def gate(op, a, b):
        index = WIRE_COUNT + len(gates)
        gates.append((op, min(a, b), max(a, b)))
        return index

    def fold(op, seq):
        out, *tail = seq
        for v in tail:
            out = gate(op, out, v)
        return out

    def bits(row):
        return [i for i in range(WIRE_COUNT) if row >> i & 1]

    lines = {}
    for row in positive:
        p, l = bits(row)
        lines.setdefault(p, []).append(l)
    separator = fold(False, [gate(True, p, fold(False, ls)) for p, ls in lines.items()])
    assert len(gates) == 56
    output = [gate(False, separator, fold(True, bits(row))) for row in chosen]
    return gates, output


def clause_line(clause):
    return (" ".join(str(v) for v in clause) + " 0\n").encode("ascii")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--orbit", type=int, choices=range(318), metavar="0..317", default=0)
    p.add_argument("--gates", type=int, default=55)
    p.add_argument("--cnf", type=Path)
    p.add_argument("--control", action="store_true")
    args = p.parse_args()
    assert args.gates >= 0
    positive, negative, chosen, pair = problem(args.orbit)
    gates, output = reference_circuit(positive, chosen)
    for test in [args.gates] + ([len(gates)] if args.control else []):
        encoding = Encoding(test, positive + negative)
        rows = encoding.clauses(set(positive), chosen)
        control = args.control and test == len(gates)
        controls = encoding.assignment(gates, output) if control else None
        digest = sha256()
        count = 0
        for row in rows:
            if controls is not None:
                assert any((v > 0) == (abs(v) in controls) for v in row), row
            digest.update(clause_line(row))
            count += 1
        print(f"orbit {args.orbit}; witnesses {pair}; {test} gates; "
              f"{encoding.nvars} variables; {count} clauses; body SHA-256 {digest.hexdigest()}")
        if control:
            print("constructed shared circuit and every CNF clause checked")
        elif args.cnf:
            with args.cnf.open("wb") as out:
                out.write(f"p cnf {encoding.nvars} {count}\n".encode("ascii"))
                for row in encoding.clauses(set(positive), chosen):
                    out.write(clause_line(row))


if __name__ == "__main__":
    main()
