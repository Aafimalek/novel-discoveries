"""Check minimum exterior four-shadows around a fixed missing six."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path


def masks(size):
    return [sum(1 << i for i in labels) for labels in combinations(range(8), size)]


def union_size(items):
    union = 0
    for item in items:
        union |= item
    return union.bit_count()


outside = 0b11000000
fours = [trace for trace in masks(4) if trace & outside]
shadows = [
    sum(1 << i for i, four in enumerate(fours) if four & triple == triple)
    for triple in masks(3)
]
assert len(fours) == 55 and len(shadows) == 56

# Union the small shadow masks, without assuming any missing-six shape.
minimum = [min(map(union_size, combinations(shadows, count))) for count in range(6)]

assert minimum == [0, 2, 4, 6, 8, 9]
print(f"Minimum exterior four-shadow sizes for zero through five triples: {minimum}")
print(f"Minimum total missing fours with one missing six: {[10 + x for x in minimum]}")
print(f"{sha256(Path(__file__).read_bytes()).hexdigest()}  {Path(__file__).name}")
