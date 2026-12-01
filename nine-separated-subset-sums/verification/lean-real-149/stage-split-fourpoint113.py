"""Split a pinned Fin 117 kernel computation into five importable checks."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys


MODULE = 'NineSeparatedSubsetSums/FourPoint113Anchor0Part1.lean'
DIGEST = 'cb6b0f8b95a56f4465268daf848340ef269fcb8be45b1c436690dee5787377a4'
THEOREM = 'fourPoint113Anchor0Part1'
BASE = 117
COUNT = 117
WIDTH = 24


def main(stage):
    module = stage / MODULE
    source = module.read_bytes()
    if sha256(source).hexdigest() != DIGEST or module.with_suffix('.olean').exists():
        raise SystemExit(f'Expected the pinned, unbuilt {MODULE}')
    text = source.decode()
    marker = f'theorem {THEOREM} :'
    prefix, rest = text.split(marker)
    statement, footer = rest.split(' := by decide +kernel')
    offset = f'(j.val : ℤ)+{BASE}'
    if statement.count(offset) != 2 or statement.count(f'Fin {COUNT},') != 1:
        raise SystemExit('Unexpected finite theorem body')

    chunks = []
    for start in range(0, COUNT, WIDTH):
        count = min(WIDTH, COUNT - start)
        name = f'{THEOREM}Chunk{start}'
        path = module.with_name(f'{module.stem}Chunk{start}.lean')
        if path.exists():
            raise SystemExit(f'Chunk already exists: {path}')
        chunk_statement = statement.replace(f'Fin {COUNT},', f'Fin {count},')
        chunk_statement = chunk_statement.replace(offset, f'(j.val : ℤ)+{BASE + start}')
        chunk = (prefix + f'theorem {name} :' + chunk_statement + ' := by decide +kernel' +
                 footer.replace(f'#print axioms {THEOREM}', f'#print axioms {name}'))
        chunks.append((start, count, name, path, chunk.encode()))
    assert [i for begin, n, *_ in chunks for i in range(begin, begin + n)] == list(range(COUNT))

    imports, body = prefix.split('open scoped', maxsplit=1)
    imports += 'import Lean.Elab.Tactic.Omega\n'
    for _, _, _, path, _ in chunks:
        imports += f'import NineSeparatedSubsetSums.{path.stem}\n'
    proof = ['  intro j hp', f'  have jBound : j.val < {COUNT} := j.isLt']
    indent = '  '
    for i, (start, count, name, _, _) in enumerate(chunks):
        if i + 1 < len(chunks):
            proof.append(indent + f'by_cases h{i} : j.val < {start + count}')
            first, more = indent + '· ', indent + '  '
        else:
            first, more = indent, indent
        proof.extend((
            first + f'let localIndex : Fin {count} := ⟨j.val - {start}, by omega⟩',
            more + f'have hIndex : (localIndex.val : ℤ) + {BASE + start} = (j.val : ℤ) + {BASE} := by',
            more + f'  change ((j.val - {start} : ℕ) : ℤ) + {BASE + start} = _',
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
    if manifest.get(MODULE) != DIGEST:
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
    if len(sys.argv) != 2:
        raise SystemExit('usage: stage-split-fourpoint113.py GUARDED_SOURCE')
    main(Path(sys.argv[1]).resolve())
