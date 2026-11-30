#!/usr/bin/env python3
"""Rebuild the exact 9-variable models of all 293 open branch duties.

The 171 open duties (122 wide + 49 close) are those left by the verified
close-triple screen and reflected wide split.  A wide duty is the union of
two branch models (low45: e <= 4.5, high6: e >= 6, with e = x8 - x7), so
there are 122*2 + 49 = 293 branch models.  Each model is produced by the
archived, verified generator code itself:

  wide  : reflected_split.model(branch, word)        (exact-reflected-replay)
  close : close_total_root.model(word) for the 49 words without an exact
          certificate in close-total-*.json            (close-triple-replay)

Both archives are checked against the SHA-256 values pinned in the repo
(RELEASE-SHA256SUMS / SHA256SUMS) before extraction.  No solver is run.
Usage: build_duty_models.py REFLECTED.tar.gz CLOSE.tar.gz OUT.json
"""
import hashlib, json, sys, tarfile, tempfile
from pathlib import Path

REFLECTED_SHA = '44cdc587d39deb080b22c30ffe2c30c355d9a004e52da1bf3112fcb2b6f933a7'
CLOSE_SHA = '53fb7ef2568a509ba5695d3b63960f95af6b69719525498ea5c0822462f771aa'


def extract(tgz, sha, dest):
    blob = Path(tgz).read_bytes()
    assert hashlib.sha256(blob).hexdigest() == sha, f'{tgz}: hash mismatch'
    with tarfile.open(tgz) as t:
        t.extractall(dest, filter='data')


def main(refl, close, out):
    tmp = Path(tempfile.mkdtemp())
    extract(refl, REFLECTED_SHA, tmp / 'rw')
    extract(close, CLOSE_SHA, tmp / 'ct')
    sys.path.insert(0, str(tmp / 'rw'))
    import reflected_split as R
    words = R.shortlist()
    assert len(words) == 122
    duties = []
    for i, w in enumerate(words):
        for br in ('low45', 'high6'):
            A, b = R.model(br, w)
            duties.append({'id': f'W{i:03d}-{br}', 'word': w, 'kind': 'wide', 'branch': br,
                           'rows': [[list(map(int, a)), int(z)] for a, z in zip(A, b)]})
    # The close generator lives in a different archive; isolate its imports.
    for k in [k for k in sys.modules if k in ('reflected_split', 'wide_e4', 'wide_e3', 'close_total_root',
                                               'two_way_root', 'normalized_root', 'central_branch',
                                               'central_root_lp', 'floor148_root', 'central_matching',
                                               'moment_central_lp', 'rank_moment_arithmetic')]:
        del sys.modules[k]
    sys.path = [p for p in sys.path if not p.startswith(str(tmp))]
    sys.path.insert(0, str(tmp / 'ct'))
    import close_total_root as C
    fs = tuple(tmp / 'ct' / 'certificates' / f'close-total-{j:02d}.json' for j in range(9))
    seen, rej = C.verify(fs, quick=True)
    assert len(seen) == 69 and len(rej) == 20
    surv = [w for w in C.shortlist() if w not in rej]
    assert len(surv) == 49 and set(surv) <= set(words)
    for w in surv:
        A, b = C.model(w)
        duties.append({'id': f'C{words.index(w):03d}', 'word': w, 'kind': 'close', 'branch': 'close',
                       'rows': [[list(map(int, a)), int(z)] for a, z in zip(A, b)]})
    assert len(duties) == 293
    doc = {'schema': 'nine149-open-branch-duties-v1',
           'columns': [f'x{i}' for i in range(1, 10)],
           'semantics': 'each row [a,b] means a.x <= b (strict source rows relaxed to <=)',
           'reflected_archive_sha256': REFLECTED_SHA, 'close_archive_sha256': CLOSE_SHA,
           'duties': duties}
    blob = json.dumps(doc, separators=(',', ':'), sort_keys=True).encode() + b'\n'
    Path(out).write_bytes(blob)
    print(json.dumps({'duties': len(duties), 'wide_words': 122, 'close_words': 49,
                      'sha256': hashlib.sha256(blob).hexdigest()}))


if __name__ == '__main__':
    main(*sys.argv[1:])
