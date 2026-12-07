"""Emit Lean proofs for selected rows of certificates.csv.

The generated integers are hints, not trusted: Lean rederives each packed
histogram by definitional equality before checking either distance cap.
"""
import argparse
import csv
import sys
from pathlib import Path


def packed_counts(holes, limit):
    counts = [0] * (limit + 1)
    for i, x in enumerate(holes):
        for y in holes[i + 1:]:
            if y - x > limit:
                break
            counts[y - x] += 1
    value = 0
    for count in reversed(counts):
        value = value * (len(holes) + 1) + count
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("start", type=int)
    parser.add_argument("stop", type=int)
    args = parser.parse_args()
    if not 4 <= args.start <= args.stop <= 512:
        parser.error("Require 4 <= start <= stop <= 512.")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    print("import PackedHistogram\n\nnamespace Golomb\n")
    print("set_option maxRecDepth 100000\nset_option maxHeartbeats 0")
    with Path(__file__).with_name("certificates.csv").open(newline="") as file:
        for row in csv.DictReader(file):
            b, g, m, x = (int(row[k]) for k in ("b", "g", "diameter", "deleted"))
            if not args.start <= b <= args.stop:
                continue
            q = next(q for q in range(1, b + 1) if b <= q * (q + 1) // 2)
            t = b - q * (q - 1) // 2
            holes = list(map(int, row["holes"].split()))
            more = sorted(holes + [x])
            print(f"\ntheorem both{b} : IsThreshold {b} {g} ∧ "
                  f"IsMinDiameter {g-1} {g-1+b} {m} := by")
            print(f"  apply optimaOfTwoWords {b} {g} {m} {q} {t}")
            print(f"    (certificateWord {m} {holes})\n    (certificateWord {m} {more})")
            for _ in range(4):
                print("  · decide")
            for hs in (holes, more):
                print(f"  · apply realizesPacked (D:={2*b}) (A:={packed_counts(hs, 2*b)})")
                print("    · apply adjacentSorted_sound; decide +kernel")
                print("    · decide +kernel\n    · decide +kernel\n    · decide +kernel")
                print("    · rfl\n    · decide +kernel")
    print(f"\n#print axioms both{args.stop}\n\nend Golomb")


if __name__ == "__main__":
    main()
