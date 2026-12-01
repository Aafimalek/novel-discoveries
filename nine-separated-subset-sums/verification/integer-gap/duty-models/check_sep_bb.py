#!/usr/bin/env python3
"""Independent exact checker for a unit-separation exclusion tree of one duty.

Standard library only; does not import the search code.  It loads the duty's
rows from duty-models.json (SHA-256 pinned), then walks the tree and checks
  * each separation node has a nonzero normalized c in {-1,0,1}^9 (first
    nonzero entry +1) and exactly the two children 'pos' (c.x >= 1) and
    'neg' (c.x <= -1);
  * each leaf lists rows valid on its path (duty rows or separation rows of
    that path) with multipliers y > 0, sum y_i a_i = 0 and sum y_i b_i < 0.
On a close-triple model, a 'fold' node instead uses one grouped exact
disjunction from close_fold.py. A 'wide_fold' node analogously requires the
wide-pair equality checked by wide_fold.py. Anything else (e.g. an unresolved point)
fails. An optional header 'slice':
[lo, hi] adds the rows lo <= x8-x7 (<= hi); the certificate then covers only
that slice, and coverage of a branch by slices is checked separately.
With --checkpoint, verify only the existing Farkas leaves and the open frontier.
This mode never reports a complete exclusion or grants ledger coverage.
Usage: check_sep_bb.py duty-models.json TREE.json.gz [EXPECTED_TREE_SHA256] [--checkpoint]
"""
import argparse, gzip, json, sys
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from math import lcm
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from close_fold import inequality as fold_inequality, supported as supports_fold, valid_form
from wide_fold import inequality as wide_inequality, supported as supports_wide, valid_form as valid_wide_form

CHECKPOINT_VERSION = 1
CHECKPOINT_RULES = {'sep': {'sep'}, 'fold': {'fold'}, 'wide_fold': {'sep', 'wide_fold'}}
MODELS_SHA = 'c41a06b604aa0840b0f9652061e2980a662d987304c572a2a8b8178bb75fa47c'


def strict_pairs(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise ValueError('duplicate key ' + k)
        out[k] = v
    return out


def integer_row(coeffs, rhs):
    """Return sparse integer coefficients and RHS with a common denominator."""
    scale = lcm(rhs.denominator, *(q.denominator for q in coeffs))
    terms = tuple((i, q.numerator * (scale // q.denominator))
                  for i, q in enumerate(coeffs) if q)
    return terms, rhs.numerator * (scale // rhs.denominator), scale


def verify(models_path, tree_path, expected=None, *, checkpoint=False):
    mb = open(models_path, 'rb').read()
    if sha256(mb).hexdigest() != MODELS_SHA:
        raise SystemExit('models hash mismatch')
    tb = open(tree_path, 'rb').read()
    if expected and sha256(tb).hexdigest() != expected:
        raise SystemExit('tree hash mismatch')
    doc = json.loads(gzip.decompress(tb), object_pairs_hook=strict_pairs)
    header = {'models_sha256', 'duty', 'tree'}
    if checkpoint:
        header |= {'checkpoint_version', 'search_rule'}
    if type(doc) is not dict or set(doc) - {'slice'} != header or doc['models_sha256'] != MODELS_SHA:
        raise ValueError('bad tree header')
    if checkpoint and (type(doc['checkpoint_version']) is not int or
                       doc['checkpoint_version'] != CHECKPOINT_VERSION or
                       doc['search_rule'] not in CHECKPOINT_RULES):
        raise ValueError('bad checkpoint metadata')
    sl = doc.get('slice')
    models = json.loads(mb)
    match = [d for d in models['duties'] if d['id'] == doc['duty']]
    if len(match) != 1:
        raise SystemExit('unknown duty')
    can_fold = supports_fold(match[0])
    can_wide_fold = supports_wide(match[0])
    if checkpoint and doc['search_rule'] == 'fold' and not can_fold:
        raise ValueError('folded checkpoint requires both close equalities')
    if checkpoint and doc['search_rule'] == 'wide_fold' and not can_wide_fold:
        raise ValueError('wide-fold checkpoint requires the wide-pair equality')
    base = []
    for r, b in match[0]['rows']:
        if len(r) != 9:
            raise SystemExit('bad row width')
        base.append(integer_row([Fraction(a) for a in r], Fraction(b)))
    if 'slice' in doc:
        # optional e-slice lo <= x8 - x7 <= hi (hi None = unbounded); appended after the duty rows
        if type(sl) is not list or len(sl) != 2:
            raise SystemExit('bad slice')
        lo, hi = sl
        if type(lo) is not int or not (hi is None or (type(hi) is int and hi >= lo)):
            raise SystemExit('bad slice')
        base.append(integer_row([0] * 6 + [1, -1, 0], -lo))
        if hi is not None:
            base.append(integer_row([0] * 6 + [-1, 1, 0], hi))
    stats = {'sep_nodes': 0, 'leaves': 0, 'max_depth': 0}
    frontier = 0

    @lru_cache(maxsize=32768)
    def separation_row(kind, c, sg):
        if kind == 'fold':
            co, rhs = fold_inequality(c, sg)
        elif kind == 'wide_fold':
            co, rhs = wide_inequality(c, sg)
        else:
            co, rhs = [-sg * a for a in c], -1
        return integer_row(co, rhs)

    def row_of(key, path):
        if key[0] == 'src' and len(key) == 2:
            if not (type(key[1]) is int and 0 <= key[1] < len(base)):
                raise ValueError('bad source index')
            return base[key[1]]
        if key[0] in CHECKPOINT_RULES and len(key) == 3:
            c, sg = tuple(key[1]), key[2]
            if any(type(a) is not int for a in c) or type(sg) is not int:
                raise ValueError('bad separation row')
            if (key[0], c, sg) not in path:
                raise ValueError('separation row not on path')
            return separation_row(key[0], c, sg)
        raise ValueError('bad row key')

    stack = [(doc['tree'], frozenset(), 0)]
    while stack:
        node, path, depth = stack.pop()
        if type(node) is not dict:
            raise ValueError('bad node type')
        if checkpoint and set(node) == {'open'} and node['open'] is True:
            frontier += 1
            continue
        if 'farkas' in node:
            if set(node) != {'farkas'}:
                raise ValueError('leaf keys')
            terms = []
            seen = set()
            for key, y in node['farkas']:
                kk = json.dumps(key)
                if kk in seen:
                    raise ValueError('duplicate row in leaf')
                seen.add(kk)
                y = Fraction(y)
                if y <= 0:
                    raise ValueError('nonpositive multiplier')
                co, b, scale = row_of(key, path)
                terms.append((co, b, y.numerator, y.denominator * scale))
            denominator = lcm(*(scale for _, _, _, scale in terms))
            tot = [0] * 9
            rhs = 0
            for co, b, numerator, scale in terms:
                weight = numerator * (denominator // scale)
                for j, value in co:
                    tot[j] += weight * value
                rhs += weight * b
            if any(tot) or rhs >= 0:
                raise ValueError('leaf is not a Farkas contradiction')
            stats['leaves'] += 1
            continue
        rule = next((kind for kind in CHECKPOINT_RULES if kind in node), None)
        if set(node) != {rule, 'pos', 'neg'}:
            raise ValueError('unknown node (an unresolved point is not a certificate)')
        if checkpoint and rule not in CHECKPOINT_RULES[doc['search_rule']]:
            raise ValueError('checkpoint split disagrees with its search rule')
        c = node[rule]
        if rule == 'fold':
            if not can_fold or not valid_form(c):
                raise ValueError('folded separation requires a valid form and both close equalities')
        elif rule == 'wide_fold':
            if not can_wide_fold or not valid_wide_form(c):
                raise ValueError('wide folded separation requires a valid form and the wide-pair equality')
        else:
            if len(c) != 9 or any(type(a) is not int or a not in (-1, 0, 1) for a in c) or not any(c):
                raise ValueError('bad separation vector')
            if next(a for a in c if a) != 1:
                raise ValueError('separation vector not normalised')
        stats['sep_nodes'] += 1
        stats['max_depth'] = max(stats['max_depth'], depth + 1)
        stack.append((node['pos'], path | {(rule, tuple(c), 1)}, depth + 1))
        stack.append((node['neg'], path | {(rule, tuple(c), -1)}, depth + 1))
    verdict = {'verified_checkpoint': True, 'open_nodes': frontier} if checkpoint else {'verified': True}
    return doc, {**verdict, 'duty': doc['duty'], 'slice': sl, 'word': match[0]['word'],
                 **stats, 'tree_sha256': sha256(tb).hexdigest()}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('models')
    p.add_argument('tree')
    p.add_argument('expected_digest', nargs='?')
    p.add_argument('--checkpoint', action='store_true')
    a = p.parse_args()
    _, result = verify(a.models, a.tree, a.expected_digest, checkpoint=a.checkpoint)
    print(json.dumps(result))


if __name__ == '__main__':
    main()
