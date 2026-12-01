#!/usr/bin/env python3
"""Negative controls: the checker must reject six corruptions of a tree.
Usage: tamper_sep.py duty-models.json TREE.json.gz"""
import gzip, io, json, subprocess, sys, tempfile, copy
from pathlib import Path

models, tree = sys.argv[1], sys.argv[2]
doc = json.loads(gzip.decompress(Path(tree).read_bytes()))
CHECK = str(Path(__file__).resolve().parent / 'check_sep_bb.py')


def first(node, pred):
    st = [node]
    while st:
        n = st.pop()
        if pred(n):
            return n
        if 'sep' in n:
            st += [n['neg'], n['pos']]
    raise LookupError


def deep_leaf_parent(node):
    return first(node, lambda n: 'sep' in n and 'farkas' in n['pos'] and 'farkas' in n['neg'])


def m1(d):  # perturb a multiplier
    leaf = first(d['tree'], lambda n: 'farkas' in n)
    k, y = leaf['farkas'][0]
    leaf['farkas'][0] = [k, str(__import__('fractions').Fraction(y) * 2)]


def m2(d):  # drop a leaf row
    leaf = first(d['tree'], lambda n: 'farkas' in n and len(n['farkas']) > 1)
    leaf['farkas'].pop()


def m3(d):  # reuse the pos subtree as neg
    n = first(d['tree'], lambda n: 'sep' in n and n['pos'] != n['neg'])
    n['neg'] = copy.deepcopy(n['pos'])


def m4(d):  # zero separation vector
    d['tree']['sep'] = [0] * 9


def m5(d):  # row from off the path: flip the sign of a separation row in a leaf
    leaf = first(d['tree'], lambda n: 'farkas' in n and any(k[0] == 'sep' for k, _ in n['farkas']))
    for e in leaf['farkas']:
        if e[0][0] == 'sep':
            e[0][2] = -e[0][2]
            break


def m6(d):  # unresolved point instead of a leaf
    p = deep_leaf_parent(d['tree'])
    p['neg'] = {'point': ['0'] * 9}


ok = True
for name, f in [('perturbed multiplier', m1), ('dropped leaf row', m2), ('pos subtree reused as neg', m3),
                ('zero separation vector', m4), ('off-path separation row', m5), ('unresolved point', m6)]:
    d = copy.deepcopy(doc)
    f(d)
    with tempfile.NamedTemporaryFile(suffix='.json.gz', delete=False) as t:
        t.write(gzip.compress(json.dumps(d).encode(), mtime=0))
    r = subprocess.run([sys.executable, '-I', CHECK, models, t.name], capture_output=True, text=True)
    rejected = r.returncode != 0 and '"verified": true' not in r.stdout
    ok &= rejected
    print(f'{name}: {"rejected" if rejected else "ACCEPTED (BAD)"}')
r = subprocess.run([sys.executable, '-I', CHECK, models, tree], capture_output=True, text=True)
print('untampered:', 'accepted' if r.returncode == 0 else 'REJECTED (BAD)')
ok &= r.returncode == 0
print('all controls behave:', ok)
sys.exit(0 if ok else 1)
