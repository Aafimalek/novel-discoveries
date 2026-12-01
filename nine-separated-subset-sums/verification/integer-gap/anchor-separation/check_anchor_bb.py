#!/usr/bin/env python3
"""Independent exact checker for an anchor/separation exclusion tree.

Standard library only; it does not import the search code.  It rebuilds every
row from the pinned source JSON and the branch path, and checks
  * each anchor node has exactly the 64 children eps in {-,+}^6, for one of
    the eight non-central prefixes not yet assigned on the path;
  * each separation node has a nonzero c in {-1,0,1}^9 (first nonzero +1)
    and both children c.x >= 1 ('pos') and c.x <= -1 ('neg');
  * each leaf lists rows valid on its path with multipliers y > 0 such that
    sum y_i a_i = 0 exactly and sum y_i b_i < 0.
"""
import gzip, json, sys
from fractions import Fraction
from hashlib import sha256

SOURCE_SHA = "0579f3860262c7b1a883f54f6760ff09798cb324427aa3d09623e83e8fa23881"
NONCENTRAL = {'prefix_40', 'prefix_41', 'prefix_43', 'prefix_44', 'prefix_59', 'prefix_61', 'prefix_62', 'prefix_64'}


def strict_pairs(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise ValueError('duplicate key ' + k)
        out[k] = v
    return out


def main(src_path, tree_path, expected_sha=None):
    sb = open(src_path, 'rb').read()
    if sha256(sb).hexdigest() != SOURCE_SHA:
        raise SystemExit('source hash mismatch')
    src = json.loads(sb)
    cols = src['columns']
    if cols[:9] != ['x%d' % i for i in range(1, 10)] or len(cols) != 18:
        raise SystemExit('unexpected columns')
    if src['rows'][-1] is None:
        raise SystemExit('bad rows')
    base = []
    for r, b, _ in src['rows']:
        base.append(([Fraction(a) for a in r], Fraction(b)))
    tb = open(tree_path, 'rb').read()
    if expected_sha and sha256(tb).hexdigest() != expected_sha:
        raise SystemExit('tree hash mismatch')
    doc = json.loads(gzip.decompress(tb), object_pairs_hook=strict_pairs)
    if doc['source_sha256'] != SOURCE_SHA:
        raise SystemExit('tree is for another source')
    pats = []
    for m in range(64):
        pats.append(''.join('+' if (m >> (5 - i)) & 1 else '-' for i in range(6)))
    stats = {'anchor_nodes': 0, 'sep_nodes': 0, 'leaves': 0, 'max_sep_depth': 0}

    def row_of(key, path_anchor, path_sep):
        kind = key[0]
        if kind == 'src':
            return base[key[1]]
        if kind == 'anc':
            _, k, pat, rel = key
            if path_anchor.get(k) != pat:
                raise ValueError('anchor row not on path')
            co = [Fraction(0)] * 18
            co[cols.index(k)] = Fraction(1)
            for i, ch in enumerate(pat):
                co[i] = Fraction(-1) if ch == '+' else Fraction(1)
            if rel == '<=':
                return co, Fraction(0)
            if rel == '>=':
                return [-a for a in co], Fraction(0)
            raise ValueError(rel)
        if kind == 'sep':
            _, c, sg = key
            if (tuple(c), sg) not in path_sep:
                raise ValueError('separation row not on path')
            return [Fraction(-sg * a) for a in c] + [Fraction(0)] * 9, Fraction(-1)
        raise ValueError(kind)

    def walk(node, path_anchor, path_sep):
        if 'farkas' in node:
            if set(node) != {'farkas'}:
                raise ValueError('leaf keys')
            tot = [Fraction(0)] * 18
            rhs = Fraction(0)
            seen = set()
            for key, y in node['farkas']:
                kk = json.dumps(key)
                if kk in seen:
                    raise ValueError('duplicate row in leaf')
                seen.add(kk)
                y = Fraction(y)
                if y <= 0:
                    raise ValueError('nonpositive multiplier')
                co, b = row_of(key, path_anchor, path_sep)
                for j in range(18):
                    tot[j] += y * co[j]
                rhs += y * b
            if any(tot) or not rhs < 0:
                raise ValueError('leaf is not a Farkas contradiction')
            stats['leaves'] += 1
            return
        if 'anchor' in node:
            if set(node) != {'anchor', 'children'}:
                raise ValueError('anchor keys')
            k = node['anchor']
            if k not in NONCENTRAL or k in path_anchor or path_sep:
                raise ValueError('bad anchor node')
            if sorted(node['children']) != sorted(pats):
                raise ValueError('anchor node does not cover all 64 patterns')
            stats['anchor_nodes'] += 1
            for pat in pats:
                walk(node['children'][pat], {**path_anchor, k: pat}, path_sep)
            return
        if 'sep' in node:
            if set(node) != {'sep', 'pos', 'neg'}:
                raise ValueError('sep keys')
            c = node['sep']
            if len(c) != 9 or any(a not in (-1, 0, 1) for a in c) or not any(c):
                raise ValueError('bad separation vector')
            if next(a for a in c if a) != 1:
                raise ValueError('separation vector not normalised')
            stats['sep_nodes'] += 1
            stats['max_sep_depth'] = max(stats['max_sep_depth'], len(path_sep) + 1)
            walk(node['pos'], path_anchor, path_sep | {(tuple(c), 1)})
            walk(node['neg'], path_anchor, path_sep | {(tuple(c), -1)})
            return
        raise ValueError('unknown node (an unresolved point is not a certificate)')

    walk(doc['tree'], {}, frozenset())
    print(json.dumps({'verified': True, **stats}))


if __name__ == '__main__':
    main(*sys.argv[1:])
