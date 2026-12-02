"""Apply proof-local strict-lint repairs to the pinned Lean 4.36 derivative."""
from hashlib import sha256
from pathlib import Path
import sys


REPAIRS = {
    'FinalTwoSearch.lean': (
        ('rw [decide_eq_true_eq, ← opp]\n  push_neg\n',
         'rw [decide_eq_true_eq, ← opp]\n  push Not\n'),
    ),
    'FourPointBudget.lean': (
        ('simp [fourPointLookupPenalty, Array.getElem?_eq_none (Nat.le_refl T.size)]',
         'simp [fourPointLookupPenalty]'),
    ),
    'CriticalLiftedStep.lean': (
        ('(hi : i < bound) (hj : j < bound)\n    (h : v i ≤ v j) : i ≤ j',
         '(hi : i < bound) (_hj : j < bound)\n    (h : v i ≤ v j) : i ≤ j'),
        ('cases b <;> cases c\n  · have he : v j - v i = x := by simp [hi, hj, liftScore] <;> ring\n',
         'cases b <;> cases c\n  · have he : v j - v i = x := by simp [hi, hj, liftScore]\n'),
        ('have he : v j - v i = x + M := by simp [hi, hj, liftScore] <;> ring\n',
         'have he : v j - v i = x + M := by simp [hi, hj, liftScore]; ring\n'),
        ('have he : v i - v j = M - x := by simp [hi, hj, liftScore] <;> ring\n',
         'have he : v i - v j = M - x := by simp [hi, hj, liftScore]\n'),
        ('have he : v j - v i = x := by simp [hi, hj, liftScore] <;> ring\n',
         'have he : v j - v i = x := by simp [hi, hj, liftScore]\n'),
    ),
    # `dsimp [o]` closes the `+0` goal and leaves one goal otherwise.
    'FourPoint117CachedShard.lean': (
        ('have e : o.val+0=t := by dsimp [o] <;> omega', 'have e : o.val+0=t := by dsimp [o]'),
        *((f'have e : o.val+{n}=t := by dsimp [o] <;> omega', f'have e : o.val+{n}=t := by dsimp [o]; omega')
          for n in (2, 4, 6, 8, 10)),
    ),
    'FourPoint118CachedShard.lean': (
        ('have e : o.val+0=t := by dsimp [o] <;> omega', 'have e : o.val+0=t := by dsimp [o]'),
        *((f'have e : o.val+{n}=t := by dsimp [o] <;> omega', f'have e : o.val+{n}=t := by dsimp [o]; omega')
          for n in (2, 4, 6, 8)),
    ),
    'CachedSearchTree.lean': (
        ('simp only [hn,true_and, Nat.succ_sub_one, Nat.succ_eq_add_one,\n      Nat.add_assoc,',
         'simp only [hn,true_and, Nat.succ_sub_one,\n      Nat.add_assoc,'),
    ),
    'RealReduction.lean': (
        ('    change Int.fract (w (Fin.last 8)) ≤ d\n    change M - ', '    change M - '),
        ('push_cast <;> exact sf)', 'push_cast; exact sf)'),
    ),
    'FinsetSlab.lean': (
        ('private theorem slabScore_mono', 'omit [DecidableEq ι] in\nprivate theorem slabScore_mono'),
    ),
    'ProjectionLift.lean': (
        ("if_false, if_true, add_zero] at h h'", "ite_false, ite_true, add_zero] at h h'"),
        ('Bool.false_eq_true, if_false, add_zero]', 'Bool.false_eq_true, ite_false, add_zero]'),
        ('if_false, if_true, add_zero]\n', 'ite_false, ite_true, add_zero]\n'),
        ('simp only [liftScore, if_true]', 'simp only [liftScore, ite_true]'),
    ),
    'SubsetMask.lean': (
        ('decide_eq_true_eq, rep k, rep (k-a)', 'decide_eq_true_eq, rep (k-a)'),
        ('by simp [Nat.testBit_land, hm, hn]\n    simpa [h] using hz',
         'by simp [hm, hn]\n    simp [h] at hz'),
    ),
}


def main(stage):
    manifest = stage / 'SHA256SUMS'
    rows = manifest.read_text().splitlines()
    project = 'NineSeparatedSubsetSums'
    updates = []
    for source, replacements in REPAIRS.items():
        relative = f'{project}/{source}'
        path = stage / relative
        raw = path.read_bytes()
        text = raw.decode('utf-8')
        if all(new in text and (old in new or text.count(old) == 0) for old, new in replacements):
            continue
        row = f'{sha256(raw).hexdigest()}  {relative}'
        if rows.count(row) != 1 or path.with_suffix('.olean').exists():
            raise SystemExit(f'Unexpected manifest or built object for {relative}')
        for old, new in replacements:
            if text.count(old) != 1:
                raise SystemExit(f'Source text differs at {relative}')
            text = text.replace(old, new)
        data = text.encode('utf-8')
        digest = sha256(data).hexdigest()
        rows[rows.index(row)] = f'{digest}  {relative}'
        updates.append((path, data, digest, relative))
    for path, data, digest, relative in updates:
        path.write_bytes(data)
        print(f'{digest}  {relative}')
    manifest.write_bytes(('\n'.join(rows) + '\n').encode())
    print(f'{sha256(manifest.read_bytes()).hexdigest()}  SHA256SUMS')


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('usage: stage-lean436-lint-fixes.py GUARDED_SOURCE')
    main(Path(sys.argv[1]))
