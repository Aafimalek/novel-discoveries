"""Apply the strict unused-tactic repair to the generated packed certificates.

The generated packed `*Checked` modules prove each reindexing step with
`by dsimp [z] <;> omega`.  `dsimp` leaves exactly one goal, so Lean 4.36's
unused-tactic linter asks for `;` instead of `<;>`.  This step replaces
the combinator in every staged module that contains the pattern.  A
digest pins the exact set of affected modules and their input bytes.
"""
from hashlib import sha256
from pathlib import Path
import sys


OLD = b'by dsimp [z] <;> omega'
NEW = b'by dsimp [z]; omega'
FILES, OCCURRENCES = 494, 2741
INPUT_DIGEST = '929165acc626be74b61b6f1e59e80f7b1184e4a653d677223690fe4ccfa815d2'


def main(stage):
    order = (stage / 'BUILD_ORDER.txt').read_text().splitlines()
    manifest_path = stage / 'SHA256SUMS'
    manifest = {path: digest for digest, path in
                (row.split('  ', 1) for row in manifest_path.read_text().splitlines())}
    affected = [src for src in order if OLD in (stage / src).read_bytes()]
    if not affected and sum(NEW in (stage / src).read_bytes() for src in order) == FILES:
        print('Packed lint repair already applied.')
        return
    listing = ''.join(f'{sha256((stage / src).read_bytes()).hexdigest()}  {src}\n' for src in affected)
    count = sum((stage / src).read_bytes().count(OLD) for src in affected)
    digest = sha256(listing.encode()).hexdigest()
    print(f'{len(affected)} modules, {count} occurrences, input digest {digest}')
    if (len(affected), count) != (FILES, OCCURRENCES) or digest != INPUT_DIGEST:
        raise SystemExit('The affected modules differ from the pinned input')
    for src in affected:
        path = stage / src
        if path.with_suffix('.olean').exists() or manifest[src] != sha256(path.read_bytes()).hexdigest():
            raise SystemExit(f'Unexpected manifest or built object for {src}')
    for src in affected:
        path = stage / src
        data = path.read_bytes().replace(OLD, NEW)
        path.write_bytes(data)
        manifest[src] = sha256(data).hexdigest()
    manifest_path.write_bytes(''.join(f'{manifest[p]}  {p}\n' for p in sorted(manifest)).encode())
    print(f'{sha256(manifest_path.read_bytes()).hexdigest()}  SHA256SUMS')


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('usage: stage-lean436-packed-lint.py STAGE')
    main(Path(sys.argv[1]).resolve())
