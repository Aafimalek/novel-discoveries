"""Check which size-eleven primal failures contain a size-ten primal failure."""

from collections import Counter
import json
from pathlib import Path

from posets import canonical


HERE = Path(__file__).resolve().parent


def load(n):
    path = HERE / f"codex-census-{n}-failures.json"
    return [tuple(row["down"]) for row in json.loads(path.read_text())]


def delete(down, vertex):
    lower_bits = (1 << vertex) - 1
    return tuple((mask & lower_bits) | ((mask >> (vertex + 1)) << vertex)
                 for i, mask in enumerate(down) if i != vertex)


def relation(down, omit=None):
    labels = [i for i in range(len(down)) if i != omit]
    return [[bool(down[b] & (1 << a)) for b in labels] for a in labels]


def signatures(order):
    return [(sum(order[a]), sum(row[a] for row in order)) for a in range(len(order))]


def isomorphic(left, right):
    left_signatures, right_signatures = signatures(left), signatures(right)
    if Counter(left_signatures) != Counter(right_signatures):
        return False
    candidates = [
        [b for b, target in enumerate(right_signatures) if source == target]
        for source in left_signatures
    ]
    order = sorted(range(len(left)), key=lambda a: len(candidates[a]))
    matching = {}

    def match(depth, used):
        if depth == len(order):
            return True
        a = order[depth]
        for b in candidates[a]:
            if b in used or any(left[a][x] != right[b][y] or left[x][a] != right[y][b]
                                for x, y in matching.items()):
                continue
            matching[a] = b
            if match(depth + 1, used | {b}):
                return True
            del matching[a]
        return False

    return match(0, set())


def main():
    smaller, larger = load(10), load(11)
    assert (len(smaller), len(larger)) == (9, 199)
    smaller_set = set(smaller)
    smaller_relations = [relation(down) for down in smaller]
    stats = Counter()
    for down in larger:
        hits = []
        for vertex in range(11):
            fast = canonical(delete(down, vertex)) in smaller_set
            raw = relation(down, vertex)
            direct = any(isomorphic(raw, target) for target in smaller_relations)
            assert fast == direct, (down, vertex)
            if direct:
                hits.append(vertex)
        stats["some" if hits else "none"] += 1
        stats["deletions"] += len(hits)
        stats["minimal"] += any(down[v] == 0 for v in hits)
        stats["maximal"] += any(all(not mask & (1 << v) for mask in down) for v in hits)
    print("2,189 single deletions checked by both canonical forms and direct order isomorphisms")
    print(json.dumps(stats, sort_keys=True))


if __name__ == "__main__":
    main()
