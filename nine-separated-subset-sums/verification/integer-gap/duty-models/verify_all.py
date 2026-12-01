#!/usr/bin/env python3
"""Run check_sep_bb.py on every certs/*.json.gz and print a markdown table.
Each certificate's expected SHA-256 is taken from certs/SHA256SUMS.
Usage: verify_all.py duty-models.json"""
import json, subprocess, sys
from pathlib import Path

here = Path(__file__).resolve().parent
sums = {l.split()[1].lstrip('*'): l.split()[0]
        for l in (here / 'certs' / 'SHA256SUMS').read_text().split('\n') if l.strip()}
rows, ok = [], True
for name in sorted(sums):
    r = subprocess.run([sys.executable, '-I', str(here / 'check_sep_bb.py'), sys.argv[1], str(here / 'certs' / name),
                        sums[name]], capture_output=True, text=True)
    if r.returncode:
        ok = False
        rows.append(f'| {name} | FAILED: {r.stderr.strip()[-80:]} |')
        continue
    d = json.loads(r.stdout)
    rows.append(f"| {d['duty']} | `{d['word']}` | closed, checked | {d['leaves']:,} | {d['max_depth']} | `{d['tree_sha256']}` |")
print('| Duty | Word | Status | Leaves | Max depth | Certificate SHA-256 |')
print('| --- | --- | --- | ---: | ---: | --- |')
print('\n'.join(rows))
print(f'\n{len(sums)} certificates, all verified: {ok}')
sys.exit(0 if ok else 1)
