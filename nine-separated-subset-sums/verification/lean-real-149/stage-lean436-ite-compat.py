"""Update the deprecated core conditional lemma names in the frozen replay."""
from hashlib import sha256
from pathlib import Path
import re
import sys


MANIFEST = 'b929f07999e94a7c57a20ee750059006a62b3a28508ebd64cbce29d59500e9d3'
ALIASES = {
    b'if_pos': b'ite_eq_left',
    b'if_neg': b'ite_eq_right',
    b'dif_pos': b'dite_eq_left',
    b'dif_neg': b'dite_eq_right',
}
FILES = {
    'CriticalOffsets.lean': ('d764515af27ce6bfe234e4650e03fbae25df91e354e6ebfe7c7a9a27d8b65767', 1),
    'FinalTwoSearch.lean': ('0fe73d6037bec8e0897c0e11cae082ec7d0da4457b9d9816627003eda2d6a01c', 1),
    'IntegerSearchSound.lean': ('2416552b8aea33f707278f379f0d99d70878b3a590991dd2203a79069a5711b0', 1),
    'IntegerSearchWindowedCap.lean': ('325904497ab44ec3a8906fa763bad856a3a83d9a5e86884108d6b1b55f94e45e', 4),
    'PairPackingDual.lean': ('8f6e3041b424def8507f98e6ff2b84edd31572c6c91412eb84e171f3d5090e63', 1),
}
OLD_NAME = re.compile(rb'(?<![A-Za-z0-9_])(?:if_neg|if_pos|dif_neg|dif_pos)(?![A-Za-z0-9_])')


def main(stage):
    manifest_path = stage / 'SHA256SUMS'
    original = manifest_path.read_bytes()
    if sha256(original).hexdigest() != MANIFEST or next(stage.rglob('*.olean'), None):
        raise SystemExit('Extract a fresh copy of the exact original source archive')
    manifest = original
    updates = []
    for name, (digest, occurrences) in FILES.items():
        relative = Path('NineSeparatedSubsetSums') / name
        path = stage / relative
        old = path.read_bytes()
        new, count = OLD_NAME.subn(lambda match: ALIASES[match[0]], old)
        row = f'{digest}  {relative.as_posix()}\n'.encode()
        if sha256(old).hexdigest() != digest or count != occurrences or manifest.count(row) != 1:
            raise SystemExit(f'Deprecated aliases or manifest changed in {relative}')
        new_digest = sha256(new).hexdigest()
        manifest = manifest.replace(row, f'{new_digest}  {relative.as_posix()}\n'.encode())
        updates.append((path, new, new_digest, count))
    for path, data, digest, count in updates:
        path.write_bytes(data)
        print(f'{digest}  {path.relative_to(stage).as_posix()} ({count} deprecated names replaced)')
    manifest_path.write_bytes(manifest)
    print(f'{sha256(manifest).hexdigest()}  SHA256SUMS')


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('usage: stage-lean436-ite-compat.py FRESH_EXTRACTED_SOURCE')
    main(Path(sys.argv[1]))
