"""Fit the pinned closure under the strict 2450 MiB Lean limit.

Under Lean 4.36 on Linux, importing `Mathlib.Tactic` alone exceeds the
2450 MiB interpreter limit.  Every other Mathlib import of the closure
loads together in about 1.8 GB.  The five modules that import the umbrella
use only `linarith`, `ring`, `norm_num` and core tactics, so the umbrella
is replaced by those three Mathlib tactic modules.

Downstream modules that relied on a declaration reaching them only through
the umbrella import it directly instead.  The narrower environment also
makes one `change` in `Cube` a no-op; the strict unused-tactic linter
rejects it, so that line is removed.  Theorem statements keep their bytes.
"""
from hashlib import sha256
from pathlib import Path
import sys


UMBRELLA = 'import Mathlib.Tactic\n'
NARROW = 'import Mathlib.Tactic.Linarith\nimport Mathlib.Tactic.Ring\nimport Mathlib.Tactic.NormNum\n'
# Real floors need `FloorRing ℝ`, which the umbrella supplied.
NARROW_REAL = NARROW + 'import Mathlib.Data.Real.Archimedean\n'
# source: (pinned SHA-256 of the input, ((old, new), ...)); each old occurs once.
REPAIRS = {
    'Cube.lean': ('acc2f5c9145e42802cd5d65ec14e6e7dfed32582cbb2a1b85814264469f65376', (
        (UMBRELLA, NARROW),
        ('    ext p\n    change p ∈ A₀ ∪ A₁ ↔ p ∈ A\n', '    ext p\n'),
    )),
    'FractionReflect.lean': ('9fc65c0e512c06f08fbcd161752643f9a653a89b49a1a28ea11d8359c8be82b0', (
        (UMBRELLA, NARROW_REAL),
    )),
    'CriticalLiftedStep.lean': ('1df4a599f1395f5caec7320b029cf907dbbf55639744de9a11e9c38001aa7d34', (
        (UMBRELLA, NARROW_REAL),
    )),
    'FloorErrors.lean': ('39a42b22a11f7e800b88821c2726c660fda3d3f5aa72a440a6a19739307b1c1b', (
        (UMBRELLA, NARROW_REAL),
    )),
    'RealReduction.lean': ('1624ff216426625a85dafd8840f8613c0ae66bcaa45d2fb88d513d7e3c9174d6', (
        (UMBRELLA, NARROW_REAL),
    )),
    # `FloorRing ℝ` previously arrived through Weighted -> Cube -> Mathlib.Tactic.
    'GapBlock.lean': ('5664fe0623f80a52c1f35fbd4d4d6a8c652446be39d637e9d57df23ff0eaa600', (
        ('import Mathlib.Algebra.Order.Floor.Ring\n',
         'import Mathlib.Algebra.Order.Floor.Ring\nimport Mathlib.Data.Real.Archimedean\n'),
    )),
    # `interval_cases` previously arrived through Cube -> Mathlib.Tactic.
    'Profile158.lean': ('bb653af84465fcf1405aa7fe8c81060f947df7e5ad728a760eb1ca0d606514f2', (
        ('import NineSeparatedSubsetSums.Cube\n',
         'import NineSeparatedSubsetSums.Cube\nimport Mathlib.Tactic.IntervalCases\n'),
    )),
    # `tauto` previously arrived through the umbrella imported upstream.
    'RoundedNoCollision.lean': ('ba94fa6031bf6cd01df1a374f439d334d66d0181edb44373ab8662aaa4f77b12', (
        ('import Mathlib.Data.Finset.SDiff\n',
         'import Mathlib.Data.Finset.SDiff\nimport Mathlib.Tactic.Tauto\n'),
    )),
}


def apply(text, replacements, relative):
    for old, new in replacements:
        if text.count(old) != 1:
            raise SystemExit(f'Source text differs at {relative}')
        text = text.replace(old, new)
    return text


def main(stage):
    manifest = stage / 'SHA256SUMS'
    rows = manifest.read_text().splitlines()
    updates = []
    for source, (digest, replacements) in REPAIRS.items():
        relative = f'NineSeparatedSubsetSums/{source}'
        path = stage / relative
        raw = path.read_bytes()
        if sha256(raw).hexdigest() != digest:
            text = raw.decode('utf-8')
            if all(text.count(new) == 1 and (old in new or text.count(old) == 0)
                   for old, new in replacements):
                continue  # already applied on this stage
            raise SystemExit(f'Unexpected source for {relative}')
        row = f'{digest}  {relative}'
        if rows.count(row) != 1 or path.with_suffix('.olean').exists():
            raise SystemExit(f'Unexpected manifest or built object for {relative}')
        data = apply(raw.decode('utf-8'), replacements, relative).encode('utf-8')
        new_digest = sha256(data).hexdigest()
        rows[rows.index(row)] = f'{new_digest}  {relative}'
        updates.append((path, data, new_digest, relative))
    for path, data, digest, relative in updates:
        path.write_bytes(data)
        print(f'{digest}  {relative}')
    manifest.write_bytes(('\n'.join(rows) + '\n').encode())
    print(f'{sha256(manifest.read_bytes()).hexdigest()}  SHA256SUMS')


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('usage: stage-lean436-narrow-imports.py STAGE')
    main(Path(sys.argv[1]).resolve())
