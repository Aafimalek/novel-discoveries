#!/usr/bin/env python3
"""Check that the pinned ID0/m=9 source extends the regenerated W000-high6 model.

The 45 'prior[i]' rows of source-id000-m9.json, restricted to x1..x9 (all
prefix coefficients are zero there), must equal the 45 rows of W000-high6
in order.  Standard library only.
Usage: check_id0_m9_link.py duty-models.json source-id000-m9.json
"""
import json, sys
from fractions import Fraction
from hashlib import sha256

MODELS_SHA = 'c41a06b604aa0840b0f9652061e2980a662d987304c572a2a8b8178bb75fa47c'
SOURCE_SHA = '0579f3860262c7b1a883f54f6760ff09798cb324427aa3d09623e83e8fa23881'
mb, sb = open(sys.argv[1], 'rb').read(), open(sys.argv[2], 'rb').read()
assert sha256(mb).hexdigest() == MODELS_SHA and sha256(sb).hexdigest() == SOURCE_SHA
duty = next(d for d in json.loads(mb)['duties'] if d['id'] == 'W000-high6')
src = json.loads(sb)
prior = [(r, b) for r, b, lab in src['rows'] if lab.startswith('prior[')]
assert [lab for _, _, lab in src['rows'][:len(prior)]] == [f'prior[{i}]' for i in range(len(prior))]
assert len(prior) == len(duty['rows']) == 45 and duty['word'] == '------+++'
for (r, b), (a, z) in zip(prior, duty['rows']):
    assert all(Fraction(t) == 0 for t in r[9:])
    assert [Fraction(t) for t in r[:9]] == [Fraction(t) for t in a] and Fraction(b) == z
extra = [lab for _, _, lab in src['rows'][45:]]
assert extra[:2] == ['floor gap lower', 'floor gap upper (closed outward)']
print(json.dumps({'linked': True, 'shared_prior_rows': 45, 'source_extra_rows': len(extra),
                  'slice': 'x8-x7 in [9,10] (source rows 45,46)'}))
