"""Independently compare staged G510 Lean proof leaves with the exact DIMACS."""
import argparse
from hashlib import sha256
from itertools import combinations, permutations
from pathlib import Path
import re

CNF_SHA = "402a62b9e2c4fabdecf8668d9df85f41c2011f2e3b17697cfa424d82ae8723e9"
EDGE_SHA = "c6178b5a6ee12f9469d33f2cdac51e6e76b3cc6b39d3bd2358b0f97a894aac0a"
V = 510
K = 4
E = 2504
ROWS = V + K * E + 3
EDGE = re.compile(r"edgeLeaf (\d+) (\d+) (\d+) \(edges(\d+)_at (\d+) (\d+) (\d+) rfl\) \(by decide\)")
VERTEX = re.compile(r"vertexLeaf (\d+) \(by decide\)")
FIXED = re.compile(r"fixedLeaf (\d+) (\d+) \(by decide\)")
BAND = re.compile(r"^theorem (bridge\d+) : expected\.subsumes \(g510_raw (\d+) (\d+)\) :=\n(.*?)^#print axioms \1$", re.M | re.S)
ROOT = re.compile(r"^theorem core_subsumed : expected\.subsumes HN\.G510\.core\.cnf :=\n(.*?)^#print axioms core_subsumed$", re.M | re.S)


def bind(path, digest):
    data = path.read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"{path.name} does not match its pinned bytes")
    return data


class Expression:
    def __init__(self, text):
        self.text = text
        self.pos = 0

    def parse(self, pattern):
        while self.pos < len(self.text) and self.text[self.pos].isspace():
            self.pos += 1
        m = pattern.match(self.text, self.pos)
        if m is None:
            raise ValueError(f"unexpected staged proof at {self.text[self.pos:self.pos+90]!r}")
        self.pos = m.end()
        return m.groups()

    def exact(self, atom):
        self.parse(re.compile(re.escape(atom)))

    def tree(self, lo, hi, terminal):
        if terminal(self, lo, hi):
            return
        self.exact("combine")
        mid = lo + (hi - lo) // 2
        for begin, end in ((lo, mid), (mid, hi)):
            self.exact("(")
            self.tree(begin, end, terminal)
            self.exact(")")

    def done(self):
        if self.text[self.pos:].strip():
            raise ValueError("extra proof tokens")


def source_pattern(path, regex):
    found = regex.findall(path.read_text(encoding="utf-8"))
    if len(found) != 1:
        raise ValueError(f"expected one proof declaration in {path.name}")
    return found[0]


def solve_inputs(cnf, edges):
    header, *rows = bind(cnf, CNF_SHA).decode("ascii").splitlines()
    eheader, *edge_lines = bind(edges, EDGE_SHA).decode("ascii").splitlines()
    if header != f"p cnf {K * V} {ROWS}" or eheader != f"p edge {V} {E}":
        raise ValueError("input framing mismatch")
    if len(rows) != ROWS or len(edge_lines) != E:
        raise ValueError("input row count mismatch")
    clauses = [tuple(map(int, row.split())) for row in rows]
    pairs = []
    for line in edge_lines:
        kind, u, v = line.split()
        if kind != "e" or not 1 <= int(u) < int(v) <= V:
            raise ValueError(f"invalid edge row {line}")
        pairs.append((int(u) - 1, int(v) - 1))
    return clauses, pairs


def geometry_pairs(directory):
    all_pairs = []
    for shard in range(11):
        path = directory / f"G510Edges{shard:02d}.lean"
        data = path.read_bytes()
        declaration = rf"def edges{shard:02d} : List \(Fin 510 × Fin 510\) := \[(.*?)\]"
        terms = source_pattern(path, re.compile(declaration, re.S))
        pairs = [tuple(map(int, match)) for match in re.findall(r"\((\d+), (\d+)\)", terms)]
        if len(pairs) != (250 if shard < 10 else 4):
            raise ValueError(f"unexpected shard length in {path.name}")
        all_pairs.extend(pairs)
        print(f"{sha256(data).hexdigest()}  {path.name}")
    return all_pairs


def audit_fixed_triangle(clauses, pairs):
    fixed = [divmod(literal - 1, K) for literal, _ in clauses[-3:]]
    if fixed != [(0, 0), (3, 1), (4, 2)]:
        raise ValueError(f"unexpected symmetry-breaking assignments: {fixed}")
    vertices, target = zip(*fixed)
    if any(edge not in pairs for edge in combinations(vertices, 2)):
        raise ValueError("the fixed vertices do not form a triangle")
    relabelings = list(permutations(range(K)))
    for colours in permutations(range(K), len(vertices)):
        admissible = [p for p in relabelings if tuple(p[c] for c in colours) == target]
        if len(admissible) != 1:
            raise ValueError(f"no unique colour permutation for {colours}")
    print("The three fixed vertices form a triangle. All 24 proper triangle colourings admit the fixed labels.")


def verify(cnf, edges, geometry, staged):
    clauses, upstream_pairs = solve_inputs(cnf, edges)
    pairs = geometry_pairs(geometry)
    if len(set(pairs)) != E or set(pairs) != set(upstream_pairs):
        raise ValueError("staged geometry differs from the pinned edge set")
    bands = {}
    checked = set()

    def leaf(expr, lo, hi):
        if hi != lo + 1:
            return False
        if lo in checked or not 0 <= lo < ROWS:
            raise ValueError(f"invalid repeated or out-of-range row {lo+1}")
        if lo < V:
            u, = map(int, expr.parse(VERTEX))
            if u != lo:
                raise ValueError(f"wrong vertex index at row {lo+1}")
            actual = tuple(K * u + k + 1 for k in range(K)) + (0,)
        elif lo < V + K * E:
            u, v, t, shard, local, u2, v2 = map(int, expr.parse(EDGE))
            index, expected_t = divmod(lo - V, K)
            if (u, v) != pairs[index] or (u2, v2) != (u, v) or t != expected_t:
                raise ValueError(f"wrong edge endpoints or colour at row {lo+1}")
            if (shard, local) != divmod(index, 250):
                raise ValueError(f"wrong geometry lookup at row {lo+1}")
            actual = (-K * u - t - 1, -K * v - t - 1, 0)
        else:
            u, t = map(int, expr.parse(FIXED))
            if not (0 <= u < V and 0 <= t < K):
                raise ValueError(f"invalid fixed colour at row {lo+1}")
            actual = (K * u + t + 1, 0)
        if actual != clauses[lo]:
            raise ValueError(f"row {lo+1}: generated leaf {actual} differs from solver clause {clauses[lo]}")
        checked.add(lo)
        return True

    for path in sorted(staged.glob("G510RawBand*.lean")):
        name, start, stop, rhs = source_pattern(path, BAND)
        lo, hi = int(start), int(stop)
        if not 0 <= lo < hi <= ROWS or (lo, hi) in bands or name in bands.values():
            raise ValueError(f"invalid band {name}")
        expr = Expression(rhs)
        expr.tree(lo, hi, leaf)
        expr.done()
        bands[lo, hi] = name

    reached = set()

    def band(expr, lo, hi):
        if (lo, hi) in bands:
            expr.exact(bands[lo, hi])
            reached.add((lo, hi))
            return True
        if hi - lo <= 32:
            raise ValueError(f"aggregate missed a bounded core tile {lo}:{hi}")
        return False

    expr = Expression(source_pattern(staged / "G510RawBridge.lean", ROOT))
    expr.tree(0, ROWS, band)
    expr.done()
    if checked != set(range(ROWS)) or reached != bands.keys():
        raise ValueError("proof layout did not cover the full ordered core")
    audit_fixed_triangle(clauses, set(pairs))
    print(f"Solver CNF SHA-256 {CNF_SHA}")
    print(f"Edge-set input SHA-256 {EDGE_SHA}")
    print(f"{len(bands)} balanced bands cover all {ROWS} ordered clauses")
    print(f"Rows checked: {V} vertex, {K * E} edge, 3 fixed colours.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cnf", type=Path)
    parser.add_argument("edges", type=Path)
    parser.add_argument("geometry", type=Path)
    parser.add_argument("staged", type=Path)
    args = parser.parse_args()
    verify(args.cnf, args.edges, args.geometry, args.staged)
