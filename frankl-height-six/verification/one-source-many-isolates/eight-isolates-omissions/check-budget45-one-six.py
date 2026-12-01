"""Independently check the one-exception saturation and the exterior count."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path

labels = range(8)
first_fours = sorted(
    (sum(1 << label for label in points) for points in combinations(labels, 4))
)[:17]
shadow = {
    subset
    for points in combinations(labels, 3)
    for subset in (sum(1 << label for label in points),)
    if any(subset & four == subset for four in first_fours)
}
a = 17
cases = {
    (b, c, d)
    for b in range(a + 1)
    for c in range(2)
    for d in range(46 - a)
    if a + b + c + d <= 45
    and 4 * d + min(1, d) >= 3 * a
    and 32 - 2 * b - 4 * c <= 0
    and 3 * b + len(shadow) <= 4 * a
    and (not c or (a >= 10 and d >= 10 and b >= 5 and 3 * b + 25 <= 4 * a))
}
assert cases == {(14, 1, 13)}
assert 4 * 14 + 30 > 5 * a
print("Only (a,b,c,d)=(17,14,1,13) survives the previous one-exception cuts.")

max_fives = 0
for f in (5, 6):
    for a1 in range(a):
        for a2 in range(a):
            if a1 + a2 + f * (f - 1) // 2 > a:
                continue
            for b1 in range(a1 + 1):
                for b2 in range(a):
                    if 3 * b1 + 4 * b2 <= 4 * (a1 + a2):
                        max_fives = max(max_fives, f + b1 + b2)
assert max_fives == 13
print("The one-six exterior incidence system permits at most 13 missing fives.")
print(f"{sha256(Path(__file__).read_bytes()).hexdigest()}  {Path(__file__).name}")
