# One common pair of flip lengths and a disjoint cover by squares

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
