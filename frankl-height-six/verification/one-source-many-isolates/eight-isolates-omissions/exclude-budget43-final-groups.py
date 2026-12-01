"""Check the last three nonempty budget-43 projection groups."""
from collections import Counter
from functools import cache
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
PINS = {
    (3, 18): (180, "9178125ac1ad8107749851af2483cd71f94f792bc92a26e3cb75628f1204e5d6"),
    (4, 17): (3, "1a22afd5046f15ab6bacccbbb0a2c72ee637fdc9bc203c9b6c9c9875adb33a68"),
    (4, 18): (107, "a1e9b8310eae13ffbd143d6aea250eeecd6b274db80754d70988bd142401cd62"),
}
SPEC = spec_from_file_location("helper", HERE / "exclude-batch-forty-two.py")
helper = module_from_spec(SPEC)
SPEC.loader.exec_module(helper)


@cache
def heights(known):
    h = helper.independent_heights(known)
    helper.compare_reference(known, h)
    return h


def finite_capacity(exceptional, h, e, b, c, alpha, caps):
    # Every missing non-repeating triple has a nonnegative score.
    const = 8 - 2 * (len(exceptional) - e) - 2 * b - 4 * c
    if const + (8 - 2 * alpha) * 4 > 0:
        return False
    assert e == alpha == 3 and const + 4 * 4 > 0
    repeats = [group for group in combinations(exceptional, 3)
               if all(h[a | b] < 4 for a, b in combinations(group, 2))]
    assert repeats
    for L in range(4, -const // 2 + 1):
        slack = -const - 2 * L
        assert 0 <= slack <= 2
        for group in repeats:
            capacity = L + 1 + slack // 2
            for q in range(256):
                if q.bit_count() > 4:
                    continue
                joins = {q | t for t in group if q & t != q}
                if any(r.bit_count() >= 6 or h[r] >= 4 for r in joins):
                    continue
                if sum(r.bit_count() == 5 for r in joins) > slack // 2:
                    continue
                capacity += 0 if h[q] >= 6 else 1 if h[q] == 5 else L + 1 if h[q] == 4 else 1 << L
            assert capacity < 219 - 43
            caps[b, c, L][capacity] += 1
    return True


for group, (expected, digest) in PINS.items():
    path = HERE / ("refined-43-%d-%d.json" % group)
    data = path.read_bytes().replace(b"\r\n", b"\n")
    assert sha256(data).hexdigest() == digest
    print(f"{digest}  {path.name} (LF)")
    rows = json.loads(data)["open_cases"]
    assert len(rows) == expected
    shape = Counter()
    caps = {}
    for row, holes5, hole6, alpha, margin in rows:
        assert (row["t"], row["a"]) == group
        assert sum(row[key] for key in ("d", "a", "b", "c")) <= 43
        known = helper.known_traces(row, holes5, hole6)
        ex = tuple(t for t in range(256) if t.bit_count() == 3 and
                   not any(t & q == t for q in known if q.bit_count() == 4))
        assert ex == tuple(row["exceptional"]) and len(ex) == group[0]
        e, b, c = (row[key] for key in ("e", "b", "c"))
        if alpha == 4:
            helper.verify_four_core(row, holes5, hole6, alpha, margin)
            shape["co-leaf"] += 1
        else:
            assert alpha == 3
            for L in (4, 5):
                caps.setdefault((b, c, L), Counter())
            result = finite_capacity(ex, heights(frozenset(known)), e, b, c, alpha, caps)
            shape["finite-capacity" if result else "positive-score"] += 1
    assert sum(shape.values()) == expected
    peak = {key: max(hist) for key, hist in caps.items() if hist}
    print(f"Group {group}: {dict(shape)}; peak capacities {peak}.")
