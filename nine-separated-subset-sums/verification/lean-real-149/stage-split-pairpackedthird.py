"""Split a pinned PairPackedThirdTest kernel check over its fourth weight.

`pairPackedThirdShard a t` runs one level of `searchWindowedCap` over a
window of fourth weights.  The generated module `PairPackedFourthSplit`
names each branch `pairPackedFourthShard a t u` and proves that the shard is
false when every branch is false.  Each chunk checks a range of branches by
`decide +kernel`; the original module keeps its exact statement and derives
it from the chunks.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import subprocess
import sys


# (a, t): (pinned source SHA-256, branch count, [(first branch, width), ...])
PARTS = {
    (112, 10): ('60d3b95658e8a771fd075ae4aca35fd83b0a31185d5edef3ceefdad108626d4e',
                12, [(0, 9), (9, 2), (11, 1)]),
}
PROJECT = 'NineSeparatedSubsetSums'
LEMMA_MODULE = 'PairPackedFourthSplit'
LEMMA_SOURCE = '''import NineSeparatedSubsetSums.PairPackingThirdSplit

namespace NineSeparatedSubsetSums

/-- Lower end of the fourth-weight window inside `pairPackedThirdShard a t`. -/
def pairPackedFourthLower (a t : ℕ) : ℕ :=
  capacityWindow 6 (pairPackedThirdLower a + t - 1) (148 + a + (pairPackedThirdLower a + t))
    (148 ^ 2 + a ^ 2 + (pairPackedThirdLower a + t) ^ 2) 511 101691

def pairPackedFourthCount (a t : ℕ) : ℕ :=
  pairPackedThirdLower a + t - 1 + 1 - pairPackedFourthLower a t

/-- The `u`-th branch of the search performed by `pairPackedThirdShard a t`. -/
def pairPackedFourthShard (a t u : ℕ) : Bool :=
  let m := addSubsetMask (computeSubsetMask [148,a]).1 (pairPackedThirdLower a + t)
  let c := pairPackedFourthLower a t + u
  if m &&& (m <<< c) = 0 then
    searchWindowedCap 511 101691 5 (c - 1) ([148,a] ++ [pairPackedThirdLower a + t] ++ [c])
      (addSubsetMask m c) (148 + a + (pairPackedThirdLower a + t) + c)
      (148 ^ 2 + a ^ 2 + (pairPackedThirdLower a + t) ^ 2 + c ^ 2)
  else false

theorem pairPackedThirdShard_false_of_fourth (a t : ℕ)
    (h : ∀ u, u < pairPackedFourthCount a t → pairPackedFourthShard a t u = false) :
    pairPackedThirdShard a t = false := by
  cases e : pairPackedThirdShard a t with
  | false => rfl
  | true =>
    exfalso
    unfold pairPackedThirdShard at e
    dsimp only at e
    split at e
    · rw [show (6 : ℕ) = 3 + 3 by rfl, searchWindowedCap] at e
      split at e
      · obtain ⟨u, hu, good⟩ := List.any_eq_true.mp e
        have hbranch : pairPackedFourthShard a t u = true := good
        rw [h u (List.mem_range.mp hu)] at hbranch
        exact Bool.false_ne_true hbranch
      · exact Bool.false_ne_true e
    · exact Bool.false_ne_true e

#print axioms pairPackedThirdShard_false_of_fourth

end NineSeparatedSubsetSums
'''


def main(stage, a, t):
    digest, count, chunks = PARTS[a, t]
    assert [u for start, width in chunks for u in range(start, start + width)] == list(range(count))
    name = f'pairPackedThirdTest{a}_{t}'
    relative_module = f'{PROJECT}/PairPackedThirdTest{a}_{t}.lean'
    module = stage / relative_module
    source = module.read_bytes()
    if sha256(source).hexdigest() != digest or module.with_suffix('.olean').exists():
        raise SystemExit(f'Expected the pinned, unbuilt {relative_module}')
    text = source.decode()
    statement = f'theorem {name} : pairPackedThirdShard {a} {t} = false'
    head, footer = text.split(statement + ' := by decide +kernel')
    if not head.startswith(f'import {PROJECT}.PairPackingThirdSplit\n') or footer != f'\n#print axioms {name}\n':
        raise SystemExit('Unexpected PairPackedThirdTest module layout')
    options = head.split('\n', 1)[1]

    files = []
    lemma_path = stage / PROJECT / f'{LEMMA_MODULE}.lean'
    if not lemma_path.exists():
        files.append((lemma_path, LEMMA_SOURCE.encode()))
    elif lemma_path.read_bytes() != LEMMA_SOURCE.encode():
        raise SystemExit(f'Unexpected {lemma_path}')
    chunk_names = []
    for start, width in chunks:
        chunk = f'{name}Chunk{start}'
        path = module.with_name(f'{module.stem}Chunk{start}.lean')
        if path.exists():
            raise SystemExit(f'Chunk already exists: {path}')
        body = (f'import {PROJECT}.{LEMMA_MODULE}\n' + options +
                f'theorem {chunk} :\n    ∀ j : Fin {width}, pairPackedFourthShard {a} {t} (j.val + {start}) = false'
                f' := by decide +kernel\n#print axioms {chunk}\n')
        files.append((path, body.encode()))
        chunk_names.append((start, width, chunk, path.stem))

    imports = head.split('\n', 1)[0] + '\n' + f'import {PROJECT}.{LEMMA_MODULE}\n'
    imports += 'import Lean.Elab.Tactic.Omega\n'
    imports += ''.join(f'import {PROJECT}.{stem}\n' for *_, stem in chunk_names)
    proof = ['  apply pairPackedThirdShard_false_of_fourth', '  intro u hu',
             f'  have hcount : pairPackedFourthCount {a} {t} = {count} := by decide +kernel',
             '  rw [hcount] at hu']
    indent = '  '
    for i, (start, width, chunk, _) in enumerate(chunk_names):
        last = i + 1 == len(chunk_names)
        if not last:
            proof.append(indent + f'by_cases h{i} : u < {start + width}')
            first, more = indent + '· ', indent + '  '
        else:
            first, more = indent, indent
        proof.extend((
            first + f'let j : Fin {width} := ⟨u - {start}, by omega⟩',
            more + f'have hj : j.val + {start} = u := by',
            more + f'  change u - {start} + {start} = u',
            more + '  omega',
            more + 'rw [← hj]',
            more + f'exact {chunk} j',
        ))
        if not last:
            proof.append(indent + '·')
            indent += '  '
    combined = imports + options + statement + ' := by\n' + '\n'.join(proof) + '\n' + footer.lstrip('\n')
    files.append((module, combined.encode()))

    manifest_path = stage / 'SHA256SUMS'
    manifest = {path: digest for digest, path in
                (row.split('  ', 1) for row in manifest_path.read_text().splitlines())}
    if manifest.get(relative_module) != digest:
        raise SystemExit('Frozen module digest missing from stage manifest')
    old_order = (stage / 'BUILD_ORDER.txt').read_text().splitlines()
    for path, data in files:
        path.write_bytes(data)
        relative = path.relative_to(stage).as_posix()
        manifest[relative] = sha256(data).hexdigest()
        print(f'{manifest[relative]}  {relative}')
    order = subprocess.check_output(
        [sys.executable, 'source-closure.py', 'AuditLowMemoryRealAssembly147.lean'], cwd=stage
    ).decode().splitlines()
    inserted = {path.relative_to(stage).as_posix() for path, _ in files if path != module}
    if [row for row in order if row not in inserted] != old_order or set(order) - set(old_order) != inserted:
        raise SystemExit('The new build order differs outside the inserted modules')
    order_data = ('\n'.join(order) + '\n').encode()
    (stage / 'BUILD_ORDER.txt').write_bytes(order_data)
    manifest['BUILD_ORDER.txt'] = sha256(order_data).hexdigest()
    manifest_path.write_bytes(''.join(f'{manifest[path]}  {path}\n' for path in sorted(manifest)).encode())
    print(f'{len(inserted)} imports added, {len(order)} total Lean sources')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('stage', type=Path)
    parser.add_argument('--a', type=int, required=True)
    parser.add_argument('--t', type=int, required=True)
    args = parser.parse_args()
    if (args.a, args.t) not in PARTS:
        parser.error('a and t do not identify a pinned split')
    main(args.stage.resolve(), args.a, args.t)
