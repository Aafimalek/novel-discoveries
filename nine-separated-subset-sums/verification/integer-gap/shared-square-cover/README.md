# One common pair of flip lengths and a disjoint cover by squares

> **Update (2026-11-30).** The ID0/m=9 duty is now closed by a different method,
> with an independently checked exact certificate:
> [anchor patterns and unit separation](../anchor-separation/README.md).
> The pair-square rounds below remain valid necessary-condition audits.
> They are no longer needed for this duty. The bounds are still 149–161.

This strengthens [the independent signed two-flip support test](../signed-two-flip/README.md) for the ID0/m=9 six-weight magnitude model. It is a necessary occupancy condition, not a feasibility certificate for the six weights. The exact optimum remains in the established range 149–161.

## Why the test is necessary

Let the positive sorted weights be \(x_1<\dots<x_6\), put \(S=\sum_i x_i\), and set \(d_i=2x_i\) for \(i=1,2\). Flips of signs 1 and 2 commute on the sign vectors modulo simultaneous negation, and their action has eight orbits of size four. Indeed, a nonempty flip confined to the first two positions changes the sign vector but cannot negate all six positions. Thus the 32 distinct absolute magnitudes must split into eight disjoint signed squares, all with the same \((d_1,d_2)\). In each orbit, the signed representatives can be globally negated if necessary so that the signed maximum is positive. Starting at this positive corner \(c\), the four representatives are \(c,c-d_1,c-d_2,c-d_1-d_2\). The orbit containing \(S\) is all positive, because \(x_1+x_2< x_3+x_4+x_5+x_6\). A genuine cover thus has one all-positive square through the central slot and seven squares not meeting it.

The two largest noncentral magnitudes are \(S-d_1\) and \(S-d_2\): the first two distinct nonempty subset weights are \(x_1,x_2\), and both are less than half the total. Sort the noncentral lower endpoints and the upper endpoints separately; the first two positions in those sorted lists enclose the corresponding ordered magnitudes. Subtraction from the central interval bounds both deltas. The implementation uses closed intervals and permits \(d_1=d_2\) or \(d_1=0\) if the hulls permit them: these choices can only weaken the necessary test.

### Why finitely many half-grid pairs suffice

Fix the eight actual square assignments, including all signs and corner orders. For each square, shift the chosen signed boxes by \(0,d_1,d_2,d_1+d_2\), respectively. There is a suitable private corner \(c\) precisely when the four shifted intervals intersect, equivalently when each shifted lower endpoint is at most each shifted upper endpoint. Each inequality has an integer constant and a normal with both coordinates in \(\{-1,0,1\}\). This remains true when taking the intersection over all eight squares and imposing the closed integer hulls and \(d_1\le d_2\).

If the original profile came from weights, this combined bounded closed polyhedron is nonempty. It has a vertex with two linearly independent active rows, even if it is a line segment or a point. The determinant of those normals is \(\pm1\) or \(\pm2\), so Cramer's rule places the vertex on \((\tfrac12\mathbb Z)^2\). Perturbation is not needed; the test weakens continuous constraints by allowing equality at closed endpoints. Therefore testing all half-grid pairs within the hulls cannot lose any actual profile. At each pair the script enumerates feasible masks by interval intersection in doubled integer coordinates, then performs exact cover by branching on a remaining slot with the fewest available squares.

The test does not require the resulting private corners to come from a common remaining four-weight sign family or to re-attain the two order statistics. Both omissions only allow additional false positives.

## Replay

Reconstruct the two input JSON files with the exact POSIX archive instructions in the [singleton sieve replay](../singleton-tail-sieve/README.md). Then run from this directory:

```sh
python3 replay.py /path/to/extracted-singleton-sieve
```

The checker reads the pinned candidate vectors from the adjacent integer-gap directories (use `--candidate-source` to supply an equivalent input root). It checks their SHA-256 digests and the underlying exact model inequalities. On the four pinned occupancies, there are 399, 118, 231 and 121 half-grid pairs, respectively, and 169, 5, 91 and 9 have a candidate central square. No pair supports every slot. This does not newly eliminate the four occupancies; the first-flip matching test had already excluded them.

Positive controls include two genuine six-weight magnitude families, one with a mixed-sign square. A 32-slot exact-point negative control has both perfect matchings at deltas 2 and 6, and every slot has a square at that common pair, but it has no disjoint cover: the unique squares through 103 and 107 share both 105 and 111. This separates the new cover test from local signed-square support plus independent matchings.

No Lean verification or full-duty exclusion is claimed.

## Two new occupants after all 162 previous cuts

Two single-threaded SciPy 1.17.0 MILP iterations (25-second limits each) loaded all 162 [previous matching cuts](../shared-delta-multicut/README.md) before the first solve. Both found a new integer vector; both vectors were then exactly checked, including the first round's 52 new cuts before accepting the second vector.

| New top box | Selected doubled first-flip delta | Odd components at selected atom | New conditional cuts | Half-grid pairs / central-square pairs |
| --- | ---: | ---: | ---: | ---: |
| [342,346] | 189 | 2 | 52 | 358 / 216 |
| [418,418] | 40 | 4 | 56 | 231 / 16 |

Exact witness replay excludes both vectors by first-flip matching at every allowed atom and validates all 270 cumulative reusable inequalities. The shared-square replay also rejects both, for a total of 1,458 half-grid pairs across all six profiles, with no pair supporting every slot. In particular, the new [418,418] profile forces the first-flip hull down to [15,20], outside the four previously separated profiles.

The checked integer vectors and cut witnesses are packed in `rounds-after-162.json.gz`. To replay all 270 rows without invoking a solver, use:

```sh
sh audit-cuts.sh /path/to/extracted-singleton-sieve
```

Expected: `Exact replay verified 270 cut rows.` Optionally pass a second argument pointing to an alternate integer-gap checkout. The next experiment loads all 270 rows.

## Two new occupants after all 270 cuts

The same ID0/m=9 model, with all 270 prior constraints, yielded two new
integer occupancies in two single-threaded SciPy 1.17.0 / NumPy 2.4.3
iterations with a 25-second limit each. The second solve also loaded and
checked the 50 rows from the first. Each occupancy fails the first-flip
matching test at all 19 allowed doubled atoms.

| New top box | Selected doubled first-flip delta | Odd components at selected atom | New conditional cuts | Half-grid pairs / central-square pairs |
| --- | ---: | ---: | ---: | ---: |
| [406,410] | 56 | 2 | 50 | 399 / 340 |
| [370,374] | 120 | 2 | 48 | 358 / 251 |

The solver-free replay reconstructed all 368 cumulative cuts from these
and the previous witnesses. The separate signed-square checker found
zero atoms with local support on every slot in either new profile.
The exact optimum remains in 149–161. The ID0/m=9 duty remains open.

Use the singleton-sieve dependencies linked above. The scripts pin the
model and source JSONs, prior candidate inputs, and checkpoint archives.
The SHA-256 of `rounds-after-270.json.gz` is
`58d23ac7a2266cdb21414accb1b7b56d0dd18317ecfa7d65c475dcd0c2ac73d9`.

```sh
python3 resume-270.py EXTRACTED_SIEVE OUT --audit rounds-after-270.json.gz
python3 audit-270-squares.py EXTRACTED_SIEVE
```

The [solve](post-270-solve.log) and [replays](post-270-audit.log) record
the integer checks. To rerun the bounded search after installing
`scipy==1.17.0` and `numpy==2.4.3` in an isolated Python 3.13 environment:

```sh
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 \
  python3 resume-270.py EXTRACTED_SIEVE OUT --seconds 25 --rounds 2
```

Use `--from-368` to start the next search beyond this checkpoint.

## Fifth bounded solve

A single 25-second round using every one of the 368 rows yielded a new
integer occupancy with top box [418,418]. Its first-flip hull gives
11 doubled atoms, from 30 through 40. Each has an odd component. The
selected atom 40 has four odd components. The exact audit reconstructed
29 new cuts and 397 cumulative inequalities. The separate signed-square
replay found 206 half-grid pairs, 10 with a central square, and none
with local support on every slot.

The SHA-256 of `rounds-after-368.json.gz` is
`041b610aede1cf7f2927078d1ed3da2bbee7916c0436fa2a6808797976e334b0`.
The [solve](post-368-solve.log) and [replays](post-368-audit.log) record
the checks. This is again a single-occupancy elimination.

```sh
python3 resume-270.py EXTRACTED_SIEVE OUT --audit rounds-after-368.json.gz
python3 audit-270-squares.py EXTRACTED_SIEVE --after 368
python3 audit-matching-rows.py EXTRACTED_SIEVE
```

The third command checks all 397 stored row witnesses without
regenerating the trial profiles or loading the matching-cut generator.
It builds the full compatibility graph using intersections of translated
signed boxes, then independently reconstructs the outside neighborhoods
and exact row coefficients. The [standalone audit log](matching-397.log)
records its result.

To regenerate the search, pass `--from-368 --seconds 25 --rounds 1`
with the pinned solver environment above. Pass `--from-397` for the
next bounded search.

## Sixth bounded solve (451 rows)

A 25-second round using all 397 rows ended at the time limit without an
incumbent (SciPy status 1, [log](post-397-solve-25s.log)). This is
inconclusive. A 600-second round found an integer occupancy after about
40 seconds: top box [366,370], selected doubled atom 144, two odd
components there. Each of its 19 allowed atoms has odd components. The
exact audit reconstructed 54 new cuts and 451 cumulative rows. The
signed-square replay found 209 half-grid pairs, 4 with a central square,
and none with local support on every slot ([audit](post-397-audit.log)).
This is again a single-occupancy elimination.

The SHA-256 of `rounds-after-397.json.gz` is
`a3e093bbc414e67ca2ac028bdc03cba5ef4b9cf5b3a97c9d3b84054c8322c4b6`.

```sh
python3 resume-270.py EXTRACTED_SIEVE OUT --audit rounds-after-397.json.gz
python3 audit-270-squares.py EXTRACTED_SIEVE --after 397
python3 audit-matching-rows.py EXTRACTED_SIEVE --after 397
```

`resume-270.py` also had a regression. The 162-row archive relabels the
two original solve rounds as seeds, so it failed the generalized
trial-prefix check. The script again checks only cuts for that first
step, as the pre-397 version did. On Windows, `build.py prepare` writes
`model-with-sieve.json` with CRLF line endings. Normalize them to LF
before checking the pinned SHA-256 `90255c3f…02c3`
([replay log](claude-397-replay.log)).

## Pair-square method: a second flip atom and square-support cuts

The 451-row loop had eliminated one occupancy per round six times in a row.
`pair-square.py` therefore changes the model. It keeps all 1,703 + 451
earlier rows and the first-flip atom columns `d[z1]`, and adds:

1. **Second-flip atom.** Binary columns `e[z2]` for `z2 = 1..262`, with
   exactly one equal to 1.
2. **Separation rows.** `d[z1] = 0` for `z1 < 4`, and
   `sum z*e[z] - sum z*d[z] >= 4`.
3. **Order-statistic hull rows.** For each `z2`, `e[z2]=1` forces
   (a) at least two occupied noncentral boxes with `2*hi >= 2*433 - z2`,
   and (b) at most one occupied noncentral box with `2*lo > 2*438 - z2`.
4. **Second-flip matching cuts.** These are Tutte-barrier rows of
   exactly the earlier form, at shift `z2` and conditioned on `e[z2]`.
5. **Square-support cuts.** Fix a pair `(z1,z2)` and a slot `v`. Let
   `H` be a set of non-anchor slots meeting every signed square through
   `v` at that pair. The row is
   `x_v + d[z1] + sum_{z2 in Z} e[z2] - sum_{u in H} x_u <= 2`, where
   `Z` is a set of `z2` values with the same `(v,H)`. For an anchor `v`,
   drop `x_v` and use right side 1. The loop chooses `v` and a greedy `H`
   among the unoccupied slots of each proposed occupancy, at every pair
   of that occupancy's half-grid hull. The 14,152 static rows in
   `static-anchor-cuts.json.gz` do this for the nine anchors at every
   pair `4 <= z1`, `z1+4 <= z2 <= 262`, with `|H| <= 2`. They do not
   depend on an occupancy.
6. **No-goods.** If every occupied slot has local support at a hull
   pair but no exact cover exists there, forbid that occupancy at that
   pair. So far this has never been needed.

Squares are taken over the full universe of 219 slots: 210 active cells
and 9 anchors. They use the same rules as `replay.py`. Corners are
positive. The central slot is the corner of an all-positive square, and
no other square contains it.

### Why every added row is necessary

Assume six weights realize the occupancy, with all hypotheses of the
singleton-sieve model. These are the first six of nine weights whose 512
subset sums are pairwise at least 1 apart. Thus `x1 >= 1` and
`x2 - x1 >= 1`. Work in magnitude units, with `d_i = 2x_i`. Doubled
columns use `z = 2d`. Consider the actual assignment of the 32
magnitudes to the 8 signed squares (README, first section). Let `Q` be
the set of real `(d1,d2)` satisfying all of the following:

* the shifted-box intersection inequalities for these 8 squares, with
  integer constants and normals in `{-1,0,1}^2`;
* `S0 - maxhi <= d1 <= S1 - maxlo`, where `maxhi` and `maxlo` are the
  largest occupied noncentral endpoints;
* `S0 - hi2 <= d2 <= S1 - lo2`, using the second largest endpoints;
* `d1 >= 1`, `d2 - d1 >= 2` and `d2 <= 131`.

The true pair lies in `Q`. The hull bounds hold because the k-th largest
magnitude lies between the k-th largest lower endpoint and the k-th
largest upper endpoint. The two largest noncentral magnitudes are
`S-d1` and `S-d2` (README, first section). For `d2 <= 131`, note that
the anchors `[313,318]` and `[307,312]` are distinct noncentral slots.
Hence `S-d2 >= 307`, and `d2 <= 438 - 307`. Separation gives `d1 >= 2`
and `d2 - d1 >= 2`.

`Q` is a nonempty polytope in the plane. Every constraint has integer
constants and normals in `{-1,0,1}^2`. Any vertex `(d1',d2')` therefore
lies in `(1/2 Z)^2`, so `z1 = 2d1'` and `z2 = 2d2'` are integers. At
`(z1,z2)` all 8 actual squares are valid signed squares, and the
following hold.

* The first-flip interval `[S0-maxhi, S1-maxlo]` lies inside the
  selected top's `tags` range. Each square splits into two `d1`-pairs,
  so there is a perfect matching at `z1`. Thus every earlier row holds
  with `d[z1]=1`.
* Rows 1–3 hold by construction of `Q`. With `z1 >= 2`, `z1 >= 4`
  holds, and `z2 - z1 >= 4`.
* Each square also splits into two `d2`-pairs, `(c, c-d2)` and
  `(c-d1, c-d1-d2)`. Their signed differences are `d2`, which is the
  compatibility test used by the matching rows. Hence the row-4 cuts
  hold.
* Every occupied slot lies in an actual square whose four slots are all
  occupied. Any `H` meeting all squares through it contains an occupied
  slot, so the row-5 cuts hold.
* An actual exact cover exists at `(z1,z2)`, so no row-6 no-good
  applies.

Thus the true occupancy, with `d[z1]=e[z2]=1`, satisfies every row. An
infeasible pair-square relaxation would therefore exclude the ID0/m=9
duty. Such a claim requires an independently checked certificate, not
a solver status.

### Independent checks

`check-pair-square.py` does not import the generator, except under
`--compare`. It re-derives slot order and column offsets. It re-checks
every square witness by a different enumeration: it anchors at the
witness slot in each of the 4 roles and each sign, scans all slots with
progressive exact integer interval intersection, and confirms that every
square found meets `H`. It also re-checks every `d1` and `d2` matching
witness, rebuilds the structural rows independently, and re-checks
every no-good with its own exact-cover search. Its positive control is
the genuine weights 5, 6, 7, 9, 19, 38: their own pair (20,24) admits a
cover, and the shifted pair (22,24) does not. Under `--compare`, it
also checks that its square sets equal the generator's on 40 random
`(z1,z2,v)` triples.

### Optional third-flip atom (`--third`)

Flipping `x3` is also a fixed-point-free involution on the 32 sign-pattern
pairs, so the occupied slots have a perfect matching at shift `d3 = 2x3`.
`--third` adds binary columns `f[z3]` for even `z3` in `[12,402]`, exactly one
equal to 1, together with:

* hull rows: `f[z3]=1` forces at least three occupied noncentral boxes with
  `2*hi >= 2*433 - z3`, and at most three with `2*lo > 2*438 - z3`;
* Tutte-barrier matching rows at shift `z3`, conditioned on `f[z3]`.
  Identical rows at several atoms are merged as `q * sum f[z]`.

These rows are necessary. Only subsets of `{1,2}` have subset sum below
`x3`, so `S-d3` is the third or fourth largest noncentral magnitude. Fix
the actual `x3`-matching. Each matched pair restricts `d3` to an interval
with integer endpoints. The hull bounds `S0-hi3 <= d3 <= S1-lo4` and the
constants `6 <= d3 <= 201` also have integer endpoints. Here `x3 >= 3` by
separation. The four noncentral anchors `[313,318]`, `[307,312]`,
`[243,246]` and `[237,240]` give a fourth largest magnitude of at least
237. The intersection contains the true `d3`, so it is a nonempty
interval with integer endpoints and contains an integer `d3'`. At
`z3 = 2d3'` (even), every pair of the actual matching is compatible. The
hull rows hold at `z3`. These constraints are independent of `(d1,d2)`,
so this choice does not interact with the planar vertex argument above.

### Results (computation, bounded; no exclusion)

All runs use the pinned inputs, Python 3.13.17, SciPy 1.17.0 and NumPy 2.4.3,
single-threaded HiGHS unless noted. Every proposed vector was checked exactly
against every row before its cuts were generated. Every archive below passes
both the exact replay (`--audit`) and the independent checker.

| Archive | SHA-256 | Trials | Rows at last solve | Result |
| --- | --- | ---: | ---: | --- |
| `pair-square-seeds-v1.json.gz` | `416763f1…5491` | 14 | — | seed vectors only (an earlier draft without rows 2 and 5-static); not a claim |
| `static-anchor-cuts.json.gz` | `5b8a40b4…ba15` | — | 14,152 rows | rebuilt bit-for-bit by `--build-static` |
| `pair-square-v2.json.gz` | `cce67e56…11b0` | 14 seeds + 60 rounds | 53,392 | 60 new occupancies, all excluded |
| `pair-square-v3.json.gz` (`--third`) | `36709f95…f832` | 34 seeds + 43 rounds | 70,187 | 42 new occupancies (round 9: timeout), all excluded |

Full digests:
`pair-square-v2.json.gz` `cce67e5696d6eecbd9545851bd7a0f9220cb51cb650cfff9972e3e503b4e11b0`,
`pair-square-v3.json.gz` `36709f9519575141a33974fa86cb131ef622a3c627f6284729ba68e71a84f832`,
`pair-square-v3-r9.json.gz` (v3 after 9 rounds) `fc7080788cab0e33fab50b1bafa95b721559cdb3f9da4b51a791acd30eede2fe`,
`static-anchor-cuts.json.gz` `5b8a40b495ad01129c82303024fb759b1bf78a4b32c8edf29ca05585ac1aba15`.

* **v2** (HiGHS, 300 s per round): each of the 60 rounds found a new occupancy.
  At every one of its half-grid hull pairs (17,864 pairs over 74 trials), some
  occupied slot lacked local square support, so no exact-cover search or
  no-good was needed. The archive holds 3,064 new first-flip, 13,011
  second-flip and 6,722 square-support witnesses. Square witnesses mostly use
  hitting sets of size 1 or 2 (475 have `H = ∅`).
* **v3** (`--third`): rounds 1–8 used HiGHS. Round 9 reached the 300 s limit
  without an incumbent (status 1, inconclusive). On the same 55,796-row
  relaxation, `cpsat-feasibility.py` (OR-Tools 9.12.4544 CP-SAT, 2 workers,
  seed 2026) found an exactly feasible vector in 51.5 s. It was injected as
  round 10. Rounds 11–43 used CP-SAT (3 workers, 600 s limit), each finding a
  new occupancy within the limit. The run was stopped by the operator after
  round 43 for time. All 18,264 hull pairs again failed local support. There
  are 15,702 merged third-flip witnesses.
* Proposals concentrate on large top boxes: 59 of 102 solver occupancies
  across both runs have top in `[426,434]`, so `x1` is at most about 3.
  The method now removes families of occupancies (most rows involve one to
  three occupancy columns), but within this budget the solver kept finding new
  occupancies. The relaxation was never shown infeasible.

No candidate passed the necessary shared-square test, so there was nothing to
validate as a construction. **The exact optimum remains in 149–161; the
ID0/m=9 duty remains open.** CP-SAT with several workers is not
deterministic, but the replay only needs the stored vectors.

Replay (solver-free; about 10 to 25 minutes each on one core):

```sh
python3 pair-square.py EXTRACTED_SIEVE OUT --resume pair-square-v2.json.gz \
  --resume-sha cce67e5696d6eecbd9545851bd7a0f9220cb51cb650cfff9972e3e503b4e11b0 --audit
python3 check-pair-square.py EXTRACTED_SIEVE pair-square-v2.json.gz \
  --sha cce67e5696d6eecbd9545851bd7a0f9220cb51cb650cfff9972e3e503b4e11b0 \
  --static static-anchor-cuts.json.gz \
  --static-sha 5b8a40b495ad01129c82303024fb759b1bf78a4b32c8edf29ca05585ac1aba15 --compare
# the same two commands with pair-square-v3.json.gz and 36709f95...f832
python3 pair-square.py EXTRACTED_SIEVE static-rebuild.json.gz --build-static   # 5b8a40b4...ba15
```

Logs: [v2 run](pair-square-v2-run.log), [v2 audit](pair-square-v2-final-audit.log),
[v3 run](pair-square-v3-run.log), [v3 audit](pair-square-v3-final-audit.log).

To continue (needs `ortools==9.12.4544` beside the pinned SciPy/NumPy):

```sh
python3 pair-square.py EXTRACTED_SIEVE pair-square-v3-next.json.gz \
  --resume pair-square-v3.json.gz \
  --resume-sha 36709f9519575141a33974fa86cb131ef622a3c627f6284729ba68e71a84f832 \
  --solver cpsat --workers 3 --seconds 600 --rounds 100
```
