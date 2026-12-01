"""Exhaust the four-hole shadows for t=3 with a small number of fours."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path


def layer(rank):
    return tuple(mask for mask in range(256) if mask.bit_count() == rank)


fours = tuple(enumerate(layer(4)))
five_faces = tuple(sum(1 << j for j, f in fours if f & five == f) for five in layer(5))
triple_shadows = {three: sum(1 << j for j, f in fours if f & three == three) for three in layer(3)}
fixed = 7
shadows = {
    triple_shadows[fixed] | triple_shadows[left] | triple_shadows[right]
    for left, right in combinations((t for t in triple_shadows if t != fixed), 2)
}
assert min(map(int.bit_count, shadows)) == 12

for a in (12, 13, 14, 15):
    visited = 0
    most_possible_fives = 0
    for base in shadows:
        width = base.bit_count()
        if width > a:
            continue
        for added in combinations((1 << j for j, _ in fours if not base & (1 << j)), a - width):
            holes = base | sum(added)
            possible = sum((holes & faces).bit_count() >= 4 for faces in five_faces)
            most_possible_fives = max(most_possible_fives, possible)
            visited += 1
    print(f"a={a}: {visited} four-hole completions, at most {most_possible_fives} possible five holes")
    assert visited and most_possible_fives < 6

print(f"{sha256(Path(__file__).read_bytes()).hexdigest()}  {Path(__file__).name}")
