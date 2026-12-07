"""Test the two open distance lemmas of Problem4.lean in their exact Lean form.

The word is built from the Lean definitions in Schedule.lean (not from
construct.py), and the burden is the Lean `burden`:
    pairs false d w + holes among the first d sites + holes among the last d sites.
ShortBound:  burden w d < d      for 0 < d <= 3h, d <= 2b.
MiddleBound: burden w d + 1 < d  for 3h < d <= 2b.
A finite test is evidence, not a proof of either lemma.
"""
import argparse
import sys


def blocks(c, guard, small, n):
    out = []
    for i in range(1, n + 1):
        out += [guard, small - i, guard, c + i]
    return out


def odd_rows(c, a):
    out = []
    while a > 0:
        out += [c] + blocks(c, c + a, c, a)
        a -= 1
    return out + [c]


def even_rows(c, a):
    out = []
    while a > 0:
        g = c + a
        out += blocks(c, g, c + 1, a - 1) + [g, c + 1 - a, g]
        a -= 1
    return out


def cut_word(even, h, t):
    k = 2 * h + 1 + even
    word = (even_rows(h + 1, h) if even else odd_rows(h + 1, h - 1)) + [k] * t
    cut = len(word) - 1 if t >= 2 else (0 if even else 2 * (k - 3))
    return word[cut:] + word[:cut], k


def materialize(runs):
    # runs of marks separated by single holes; returns a bit mask of holes
    holes, pos = 0, 0
    for i, n in enumerate(runs):
        pos += n
        if i + 1 < len(runs):
            holes |= 1 << pos
            pos += 1
    return holes, pos  # pos = length of the word


def check(even, h, t):
    gaps, k = cut_word(even, h, t)
    b = len(gaps)
    holes, length = materialize([g - 1 for g in gaps])
    full = (1 << length) - 1
    worst_short = worst_mid = None
    for d in range(1, min(2 * b, length) + 1):
        pairs = (holes & (holes >> d)).bit_count()
        left = (holes & ((1 << d) - 1)).bit_count()
        right = (holes >> (length - d)).bit_count()
        burden = pairs + left + right
        if d <= 3 * h:
            slack = d - 1 - burden          # ShortBound needs slack >= 0
            if worst_short is None or slack < worst_short[0]:
                worst_short = (slack, d)
        else:
            slack = d - 2 - burden          # MiddleBound needs slack >= 0
            if worst_mid is None or slack < worst_mid[0]:
                worst_mid = (slack, d)
    assert full  # nonempty word
    return b, k, worst_short, worst_mid


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("heights", nargs="*", type=int, default=[16, 17, 18, 24])
    ap.add_argument("--all-t", action="store_true")
    args = ap.parse_args()
    bad = 0
    for h in args.heights:
        for even in (0, 1):
            k = 2 * h + 1 + even
            ts = range(1, k) if args.all_t else sorted({1, 2, 3, k // 2, k - 2, k - 1})
            for t in ts:
                b, k, ws, wm = check(even, h, t)
                ok = ws[0] >= 0 and (wm is None or wm[0] >= 0)
                bad += not ok
                print(f"h={h} even={even} t={t} b={b}: short slack {ws[0]} at d={ws[1]}, "
                      f"middle slack {wm[0] if wm else '-'} at d={wm[1] if wm else '-'}"
                      f"{'' if ok else '  FAIL'}")
    print("ALL PASS" if not bad else f"{bad} FAILURES")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
