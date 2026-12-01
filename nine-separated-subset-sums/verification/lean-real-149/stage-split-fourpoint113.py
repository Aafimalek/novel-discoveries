"""Split each pinned FourPoint113 kernel computation into importable checks."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import subprocess
import sys


PARTS = {
    (0, 1): (117, 117, 'cb6b0f8b95a56f4465268daf848340ef269fcb8be45b1c436690dee5787377a4'),
    (0, 3): (351, 118, '08afde424b8590fd245a67b434a60f580cc827c2ba11cf67b9015d0bcdee119b'),
    (1, 1): (117, 117, '1567b6f5ff68a2b2d43f4e4e4b2f4972f47631d1880dc3cc886b85e37043db0c'),
    (1, 3): (351, 118, '7a53eb97746c5fbc3c9b31f56405462d972a7e4cac0fed36e007c3527d945534'),
}
WIDTH = 24


def main(stage, anchor, part):
    base, count, digest = PARTS[anchor, part]
    suffix = f'113Anchor{anchor}Part{part}'
    theorem = f'fourPoint{suffix}'
    relative_module = f'NineSeparatedSubsetSums/FourPoint{suffix}.lean'
    module = stage / relative_module
    source = module.read_bytes()
    if sha256(source).hexdigest() != digest or module.with_suffix('.olean').exists():
        raise SystemExit(f'Expected the pinned, unbuilt {relative_module}')
    text = source.decode()
    marker = f'theorem {theorem} :'
    prefix, rest = text.split(marker)
    statement, footer = rest.split(' := by decide +kernel')
    offset = f'(j.val : ℤ)+{base}'
    if statement.count(offset) != 2 or statement.count(f'Fin {count},') != 1:
        raise SystemExit('Unexpected finite theorem body')

    chunks = []
    for start in range(0, count, WIDTH):
        width = min(WIDTH, count - start)
        name = f'{theorem}Chunk{start}'
        path = module.with_name(f'{module.stem}Chunk{start}.lean')
        if path.exists():
            raise SystemExit(f'Chunk already exists: {path}')
        chunk_statement = statement.replace(f'Fin {count},', f'Fin {width},')
        chunk_statement = chunk_statement.replace(offset, f'(j.val : ℤ)+{base + start}')
        chunk = (prefix + f'theorem {name} :' + chunk_statement + ' := by decide +kernel' +
                 footer.replace(f'#print axioms {theorem}', f'#print axioms {name}'))
        chunks.append((start, width, name, path, chunk.encode()))
    assert [i for begin, n, *_ in chunks for i in range(begin, begin + n)] == list(range(count))

    imports, body = prefix.split('open scoped', maxsplit=1)
    imports += 'import Lean.Elab.Tactic.Omega\n'
    for _, _, _, path, _ in chunks:
        imports += f'import NineSeparatedSubsetSums.{path.stem}\n'
    proof = ['  intro j hp', f'  have jBound : j.val < {count} := j.isLt']
    indent = '  '
    for i, (start, width, name, _, _) in enumerate(chunks):
        if i + 1 < len(chunks):
            proof.append(indent + f'by_cases h{i} : j.val < {start + width}')
            first, more = indent + '· ', indent + '  '
        else:
            first, more = indent, indent
        proof.extend((
            first + f'let localIndex : Fin {width} := ⟨j.val - {start}, by omega⟩',
            more + f'have hIndex : (localIndex.val : ℤ) + {base + start} = (j.val : ℤ) + {base} := by',
            more + f'  change ((j.val - {start} : ℕ) : ℤ) + {base + start} = _',
            more + '  omega',
            more + 'rw [← hIndex] at hp ⊢',
            more + f'exact {name} localIndex hp',
        ))
        if i + 1 < len(chunks):
            proof.append(indent + '·')
            indent += '  '
    combined = (imports + 'open scoped' + body + marker + statement +
                ' := by\n' + '\n'.join(proof) + footer)

    manifest_path = stage / 'SHA256SUMS'
    manifest = {path: digest for digest, path in
                (row.split('  ', 1) for row in manifest_path.read_text().splitlines())}
    if manifest.get(relative_module) != digest:
        raise SystemExit('Frozen module digest missing from stage manifest')
    old_order = (stage / 'BUILD_ORDER.txt').read_text().splitlines()
    for path, data in [(item[3], item[4]) for item in chunks] + [(module, combined.encode())]:
        path.write_bytes(data)
        relative = path.relative_to(stage).as_posix()
        manifest[relative] = sha256(data).hexdigest()
        print(f'{manifest[relative]}  {relative}')
    order = subprocess.check_output(
        [sys.executable, 'source-closure.py', 'AuditLowMemoryRealAssembly147.lean'], cwd=stage
    ).decode().splitlines()
    inserted = {item[3].relative_to(stage).as_posix() for item in chunks}
    if [row for row in order if row not in inserted] != old_order or set(order) - set(old_order) != inserted:
        raise SystemExit('The new build order differs outside the five chunks')
    order_data = ('\n'.join(order) + '\n').encode()
    (stage / 'BUILD_ORDER.txt').write_bytes(order_data)
    manifest['BUILD_ORDER.txt'] = sha256(order_data).hexdigest()
    manifest_path.write_bytes(''.join(f'{manifest[path]}  {path}\n' for path in sorted(manifest)).encode())
    print(f'{len(inserted)} imports added, {len(order)} total Lean sources')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('stage', type=Path)
    parser.add_argument('--anchor', type=int, default=0)
    parser.add_argument('--part', type=int, default=1)
    args = parser.parse_args()
    if (args.anchor, args.part) not in PARTS:
        parser.error('the anchor and part do not identify a pinned split')
    main(args.stage.resolve(), args.anchor, args.part)
