# The ID0/m=9 duty has no configuration (anchor patterns and unit separation)

**Status: exact rational certificate, checked independently. The necessity
argument is written below. Not Lean.**

No nine real weights satisfy all of the following:

1. every row of the pinned duty source `source-id000-m9.json`
   (SHA-256 `0579f3860262c7b1a883f54f6760ff09798cb324427aa3d09623e83e8fa23881`),
   with its 32 strict rows relaxed to `<=`;
2. for each of the nine anchor prefixes, `prefix_k = ε_k·(x1,…,x6)` for some
   `ε_k ∈ {−1,1}^6`;
3. unit separation of the 512 labeled subset sums.

Hence the ID0/m=9 duty has no configuration. Its parameters are the central
word `------+++`, `X = x8 ∈ [148,149]`, `x9 = X+1` and `e = x8−x7 ∈ [9,10]`.
The occupancy relaxations in [`../shared-square-cover`](../shared-square-cover/README.md)
left this duty open: 102 occupancies were eliminated, but the relaxation
never became infeasible. This certificate replaces them for this duty.

**The bounds remain 149–161.** A lower bound of 150 needs every duty closed.
The [close-triple screen](../../rank-cuts-below-150/close-triple-slot-grammar/RESULTS.md)
and the [reflected wide split](../../rank-cuts-below-150/reflected-wide-bands/RESULTS.md)
leave 171 duties across 122 central orientations. ID0/m=9 is only the
`e ∈ [9,10]` slice of the ID0 wide duty. This result removes that slice,
not the ID0 orientation and not any whole floor. No construction below 161
was found: the search never produced a separated point.

## Why each hypothesis is necessary

Let `x1 < … < x9` be a configuration in the duty.

* **(1)** The source is the pinned input that defines the duty. The capacity
  pilot, the singleton sieve, the matching cuts and the pair-square
  relaxation were all built from it. Relaxing strict rows to `<=` only
  enlarges the feasible set.
* **(2)** Every ranked sum `D_j` in the source is an absolute *full-support*
  nine-signed sum, as in the [central-gap note](../../rank-cuts-below-150/central-gap-restrictions.md).
  `prefix_components` writes each `D_j` as a prefix column with a sign, plus
  a combination of `x7,x8,x9`. So `prefix_k` is the first-six part
  `ε·(x1,…,x6)` of a full sign vector, with `ε ∈ {−1,1}^6`. The source rows
  `central prefix anchor ±` state the case `prefix_1 = −(x1+…+x6)`. The
  [capacity pilot](../../rank-cuts-below-150/prefix-rank-capacity-feasibility-pilot/README.md)
  says the nine anchors are first-six full-signed magnitudes. The search
  allows all 64 choices of `ε` for each of the eight non-central anchors,
  including both orientations. It does not use the anchor box ranges beyond
  what the source rows imply.
* **(3)** For distinct subsets `A ≠ B` of the nine weights,
  `|Σ_A − Σ_B| = |c·x| ≥ 1` with `c = 1_A − 1_B`. Every nonzero
  `c ∈ {−1,0,1}^9` arises this way. Thus `c·x ≥ 1` or `c·x ≤ −1` for each of
  the 9,841 such `c` with first nonzero entry `+1`.

The search uses nothing else: no occupancy cells, rank bins, `m=9` counts or
pair-square rows.

## The certificate

`anchor-separation-tree.json.gz`, SHA-256
`a357b14c7ff2b45fb822960ce8a13e006a31043c98d3d5af79879ce8c154c30b`
(2,426,632 bytes), is a finite tree with three kinds of node.

* An **anchor node** names a non-central prefix not yet fixed on its path.
  It has exactly 64 children, one per `ε ∈ {−,+}^6`. Each child adds the rows
  `prefix_k − ε·x ≤ 0` and `prefix_k − ε·x ≥ 0`.
* A **separation node** names a nonzero `c ∈ {−1,0,1}^9` with first nonzero
  entry `+1`. Its children add `c·x ≥ 1` (`pos`) and `c·x ≤ −1` (`neg`).
* A **leaf** lists rows valid on its path, each with a positive rational
  multiplier `y`, such that `Σ y_i a_i = 0` exactly and `Σ y_i b_i < 0`. This is
  a Farkas contradiction for the system `a_i·x ≤ b_i`.

A configuration satisfying (1)–(3) would follow one root-to-leaf path. It
takes its true `ε_k` at each anchor node and the true sign of `c·x` at each
separation node. It would then satisfy that leaf's rows, which is
impossible.

| Quantity | Value |
| --- | ---: |
| Anchor nodes | 1,068 |
| Separation nodes | 891 |
| Farkas leaves | 68,176 |
| Maximum separation depth | 24 |
| Anchor-pattern assignments surviving LP (float pilot) | 276 |

The search fixes the anchors in the order `61, 64, 40, 43, 41, 44, 59, 62`. At
each node, one elastic LP (SciPy 1.17.0 HiGHS, float) returns either a point
or a Farkas support.

* At a point, the search branches on the separation vector `c` with the
  smallest `|c·x|` below 1.
* At an infeasible node, a Fraction-only phase-1 simplex (`exactlp.py`) solves
  for exact multipliers on the support, falling back to all rows. The
  multipliers are checked before they are written.

The float solver only steers the search. Every claim rests on the exact
leaves. In the float pilot, each of the 276 LP-surviving anchor assignments
was closed within 57 separation-search nodes.

### Independent checks

* `check_anchor_bb.py` uses only the Python standard library and does not
  import the search code. It rebuilds every row from the pinned source bytes
  and the branch path. It checks exhaustiveness: 64 distinct patterns at each
  anchor node, both signs at each separation node, and normalized nonzero
  `c`. It then sums every leaf exactly in `Fraction`s. Any other node kind,
  such as an unresolved point, fails the check
  ([log](check.log): `verified: true`).
* `tamper.py` applies six corruptions and confirms that the checker rejects
  each ([log](tamper.log)): a dropped anchor child, a perturbed multiplier, a
  dropped leaf row, a `pos` subtree reused as `neg`, a zero separation
  vector, and a row from off the path.
* `control_witness.py` is a non-vacuity control ([log](control-witness.log)).
  It gives an exact rational point with
  `x = (25, 77/2, 343/6, 181/3, 751/6, 386/3, 833/6, 148, 149)` and the anchor
  patterns of the first LP survivor. The point satisfies all 201 source
  rows and hypothesis (2) exactly but violates 22 separation constraints.
  So (1) and (2) are consistent, and separation is what closes the duty.

## Replay

Extract the singleton-sieve archive as in [its README](../singleton-tail-sieve/README.md).
The source used is `nine149-wide-prefix-capacity-pilot/source-id000-m9.json`,
checked by hash. Checking needs only Python 3:

```sh
python3 -I check_anchor_bb.py EXTRACTED/nine149-wide-prefix-capacity-pilot/source-id000-m9.json \
  anchor-separation-tree.json.gz a357b14c7ff2b45fb822960ce8a13e006a31043c98d3d5af79879ce8c154c30b
# {"verified": true, "anchor_nodes": 1068, "sep_nodes": 891, "leaves": 68176, "max_sep_depth": 24}
python3 -I tamper.py EXTRACTED/.../source-id000-m9.json anchor-separation-tree.json.gz
```

Regenerating the tree needs `scipy==1.17.0` and `numpy==2.4.3`. The three
shards took 31, 44 and 53 minutes of wall time on a fully loaded Windows machine. Floating-point
choices may change the tree but not its validity.

```sh
for i in 0 1 2; do python3 anchor_bb.py SOURCE shard$i.json.gz --shard $i/3; done
python3 merge_shards.py anchor-separation-tree.json.gz shard0.json.gz shard1.json.gz shard2.json.gz
```

The `pilot_*` scripts are the float exploration that preceded the exact run.
`pilot_anchor_enum.py` lists the 276 LP-feasible anchor assignments in
`pilot-anchor-sols.json` (54,670 LPs). `pilot_sep_bb.py` is the float
separation search. They support no claim; the certificate above does.

## Consequences for the earlier work on this duty

* The [pair-square loop](../shared-square-cover/README.md) needs no further
  rounds for ID0/m=9. Its archives remain valid necessary-condition audits.
* The small-`x1` regime that dominated the solver's proposals (59 of 102
  tops in `[426,434]`) is covered by the same tree. No separate exclusion
  was needed. For the record, the source LP alone gives `x9 − x8 = 1`
  (rows `prior[36]` and `prior[37]`), `x1 ≥ 2`, `x2 − x1 ≥ 2`,
  `x3 ≥ 50/3` and `S6 ≥ 434`. These are float LP values, not certified here.
  The pair-square model used the weaker `x1 ≥ 1`, `x3 ≥ 3` and `S6 ≥ 433`.
* Other duties can be attacked the same way when their pinned sources are
  available: the method needs only the source rows, the anchor prefixes and
  separation.
