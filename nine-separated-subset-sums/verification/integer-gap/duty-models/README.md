# Regenerated duty models and separation certificates

**Status: work in progress. The bounds remain 149–161.** This directory
rebuilds the exact models of all open duties from pinned archives. It then
closes duties one at a time by an exact unit-separation branch-and-bound.
See the [progress table](#progress) for what is certified.

## Where the duty sources come from

The previous agent closed the `e ∈ [9,10]` slice of the ID0 wide duty
([anchor-separation](../anchor-separation/README.md)). Its input,
`source-id000-m9.json`, came from a "continuous pilot" with ranked anchor
prefixes and rank labels. **The generator of that pilot is not in this
repository.** I searched every branch and every committed `.tar.gz` in the
history of `novel-discoveries` (538 commits, 46 refs) and found only the
ID0/m=9 file. A source in that format cannot be regenerated faithfully, so
none were invented.

What can be regenerated exactly is the duty itself. The 171 open duties are
the output of two verified screens:

* [close-triple slot grammar](../../rank-cuts-below-150/close-triple-slot-grammar/RESULTS.md):
  of 122 central orientations, 73 close duties are certified and **49 close
  duties remain** (`x7 = x8 − 1`, `x9 = x8 + 1`);
* [reflected wide split](../../rank-cuts-below-150/reflected-wide-bands/RESULTS.md):
  `4.5 ≤ e < 6` is removed for every wide candidate (`e = x8 − x7`). Each of
  the **122 wide duties** is the union of a `low45` branch (`4 ≤ e ≤ 4.5`)
  and a `high6` branch (`e ≥ 6`).

That gives 122 + 49 = 171 duties and 122·2 + 49 = **293 branch models**.
`build_duty_models.py` calls the archived generator code itself:
`reflected_split.model(branch, word)` and `close_total_root.model(word)`.
The close survivors are the 69 close words minus the 20 with exact
certificates in `close-total-*.json`. It checks both archives against the
SHA-256 pinned in the repo before extracting them. It runs no solver and needs
only the standard library.

| File | SHA-256 |
| --- | --- |
| `exact-reflected-replay.tar.gz` (input) | `44cdc587d39deb080b22c30ffe2c30c355d9a004e52da1bf3112fcb2b6f933a7` |
| `close-triple-replay.tar.gz` (input) | `53fb7ef2568a509ba5695d3b63960f95af6b69719525498ea5c0822462f771aa` |
| `duty-models.json` (output, 293 models) | `c41a06b604aa0840b0f9652061e2980a662d987304c572a2a8b8178bb75fa47c` |

Duty ids: `W###-low45` and `W###-high6` for the wide branches of shortlist
word `###` (0–121, the archived order), and `C###` for a close duty, using
the same word index. Rows mean `a·x ≤ b`. Strict archived rows (`x9 < 150`,
central sum `< 2`) are relaxed to `≤`, which only enlarges each model.

**Link to the ID0/m=9 source.** `check_id0_m9_link.py` checks that the 45
`prior[i]` rows of `source-id000-m9.json` equal, in order, the 45 rows of
`W000-high6` ([log](logs/id0-m9-link.log)). The source is that model plus
`x8 − x7 ∈ [9,10]` and 154 pilot rows. So ID0/m=9 is exactly the `e ∈ [9,10]`
slice of `W000-high6`.

### Why the list is exhaustive

Suppose nine reals have unit-separated subset sums and `x9 < 150`. By the
Lean-checked bound, `x9 ≥ 149`, and [only-floor-148](../../rank-cuts-below-150/only-floor-148/README.md)
gives `148 ≤ x8 < 149`. The [normalized root](../../rank-cuts-below-150/close-triple-slot-grammar/)
(archived in the close-triple replay under `two-way-root/normalized-root`)
replaces `(x8, x9)` by `(C − ½, C + ½)` while keeping the labeled subset order
and separation, and without raising `x9`. Its exact screen leaves 124 of the 512
central orientations, and two more exact rejections leave 122.
The [global block normalization](../../rank-cuts-below-150/close-triple-slot-grammar/)
(`two-way-root/global-block-normalization.md` in the same archive) leaves two
branches per orientation: pair-wide (`e ≥ 2`) and triple-close (`e = 1`).
The written `e ≥ 3`, `e ≥ 4` and reflected `[4.5,6)` results, together with the
close-triple total row, then give exactly the 293 models here, as rows added
to that prefix. Every implication in this chain is a written proof in the
cited packets; none is Lean.

**Consequently**, if all 293 branch models close, no normalized configuration
exists, and the lower bound rises to 150. Closing every duty of one word
(`C###`, or the close certificate in the archive, plus both `W###` branches)
excludes that whole central orientation. **No bound changes until every
model closes.**

## Method: unit-separation branch-and-bound

`sep_bb.py` uses only two hypotheses: the duty rows, and
`|c·x| ≥ 1` for each of the 9,841 normalized `c ∈ {−1,0,1}^9 \ {0}`.
At each node, an elastic float LP (SciPy 1.17.0 HiGHS) either finds a point
or reports infeasibility.

* At a point, the search branches on the vector `c` with the smallest
  `|c·x| < 1`, into `c·x ≥ 1` and `c·x ≤ −1`.
* At an infeasible node, `../anchor-separation/exactlp.py` computes exact
  rational Farkas multipliers on the dual support, falling back to all rows.

A point satisfying all 9,841 constraints would be reported instead of a
certificate. It would then be validated independently on all 512 subset sums.
None has occurred.

`check_sep_bb.py` is a standard-library checker that does not import the
search. It rebuilds the rows from `duty-models.json` (hash pinned) and the
branch path. It checks both children at every separation node and sums every
leaf exactly.

Controls:

* `tamper_sep.py` applies six corruptions, and the checker rejects each
  ([log](logs/tamper-C003.log)).
* `control_rows_feasible.py` gives exact rational points satisfying all rows
  of `C003`, `W000-low45` and `W000-high6` but violating separation
  ([log](logs/control-rows-feasible.log)). So the rows alone are consistent,
  and separation is what closes a duty.

## Progress

| Duty | Word | Status | Leaves | Max depth | Certificate SHA-256 |
| --- | --- | --- | ---: | ---: | --- |
| C003 | `-----++++` | **closed, checked** ([log](logs/coverage-C003.log)) | 1,771 | 66 | `f89ee2943baa56c152eac03249998915c1b1cf6f40b3fe07b1685bd7a8adf458` |
| 14 additional close | | **closed, independently replayed** ([replay log](logs/replay-all-15.log)) | | | |
| C039 | `-+----+++` | **closed, checked** ([log](logs/C039-closed.log)) | 13,693 | 302 | `361afaf3318a1e6b328ec4c725888ebf83e174a78c020d6f789b00028f023ab8` |
| other 33 close | | open | | | |
| 122 `low45`, 122 `high6` | | open | | | |
| W000-high6 ∩ `e ∈ [9,10]` | `------+++` | closed earlier by [anchor-separation](../anchor-separation/README.md) | 68,176 | 24 | `a357b14c…c30b` |

## Bounded certificate and coverage replay

The 293 branch models regenerated with Python 3.14.4 and matched the
pinned SHA-256 byte for byte. This census contains 171 original duties
and 122 central orientations. [Regeneration log](logs/census-20261130.log)

`coverage_ledger.py` checks every model's gap domain by finding the
corresponding exact source rows. All close models force `e = 1`, and
the low wide models give `4 ≤ e ≤ 9/2`. For all 122 high wide models,
`−x7 ≤ −88`, `x8 − x9 ≤ −1` and `x9 ≤ 150` sum to
`e = x8 − x7 ≤ 61`. Combined with the high branch lower row, this
allows the ledger to check coverage on the finite interval `[6,61]`.

The ledger replays pinned trees independently of the search, with a
count limit and a wall timeout per certificate. An unsliced checked
tree covers its full model. Checked slices cover the union of their
closed intervals intersected with the model's domain. A shared endpoint
joins consecutive slices, while any open gap prevents closure. A wide
duty requires both its branch models. A central orientation requires
all its listed models closed, with close omissions supplied by the
prior exact screen. Unreplayed, timed-out, or rejected files contribute
no coverage. The separate ID0/m=9 tree works with an extended source
and is outside this ledger's automatic credit.

```sh
python3 -I coverage_ledger.py WORK/duty-models.json WORK/ledger.json --manifest certs/SHA256SUMS --limit 1 --timeout 5
python3 -B check_coverage_controls.py WORK/duty-models.json
```

This bounded pass checked C003 and recorded the other 14 handoff
certificates as awaiting replay in this invocation. To check all
currently listed certificates, use `--limit 16 --timeout 60 --checkpoint`
and a fresh output path. Checkpoint mode atomically updates the ledger
and prints each receipt before starting the next certificate. An
interruption leaves the latest completed snapshot. Pass
`--require-complete` to require closure of all
293 models from the manifests supplied in the same run. Additional
manifests use the same SHA-256 file format. [C003 ledger log](logs/coverage-C003.log)

The controls cover exact shared endpoints and genuine integer and
half-integer gaps. They also check one-node certificates outside the
model's gap domain without granting any model coverage. An insufficient
Farkas bound and invalid slice headers are rejected. [Control log](logs/coverage-controls.log)

### Full archived close-duty replay

One serial CPython 3.14.4 run independently verified all 15 archived
close-duty certificates, with 338,359 Farkas leaves and maximum depth
110. Every certificate completed within its 60-second wall limit.
The ledger closes 15 branch models and 15 original duties. The other
34 close duties and both wide branches of each orientation remain
open, with all 122 orientations still unresolved.

```sh
timeout 930s python3 -I coverage_ledger.py WORK/duty-models.json WORK/ledger-all-15.json --manifest certs/SHA256SUMS --limit 15 --timeout 60 --checkpoint
```

The [final log](logs/replay-all-15.log) contains all 15 receipts. The
compressed ledger `ledger-all-15.json.gz` has SHA-256
`9c9f7c87ae1e5abb8205ea244d353157e451ecebc46f3e85ff8ffb6b69d88caf`.
Its decompressed SHA-256 is
`2fed20a771882d970642e162e49319ad9ab236c21b25893af4c68ac1258a9d1d`.
The ledger records the checked model and checker digests. Its exact
bytes were generated with the checker at `5695008`, before the later
folded-rule metadata field was added.

### Two bounded searches

W000-high6 on `[60,61]` reached its 3,200-node limit. C039 reached
its 15,000-node limit. Both searches returned `limit` and produced
no certificate. [Producer log](logs/bounded-20261130.log)

The producer used CPython 3.14.4, `highspy==1.13.0` and
`numpy==2.4.3`, on Linux x86-64. The respective wheel SHA-256
digests are
`d3e989c7386fb71ba0ca772d5d5a1ea4de57f919c323a1220e068e485bbffb12`
and
`679f2a834bae9020f81534671c56fd0cc76dd7e5182f57131478e23d0dc59e24`.
The producer's floating-point results guide the search. Only the exact
certificate checker can grant closure.

```sh
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
timeout 45s python3 -B sep_bb_fast.py WORK/duty-models.json W000-high6 WORK/W000-high6-e60-61.json.gz --slice 60 61 --limit 3200 --strong 1
timeout 45s python3 -B sep_bb_fast.py WORK/duty-models.json C039 WORK/C039.json.gz --limit 15000 --strong 1
```

The recorded runs used the producer from `bcafec6`. The current
producer validates slice endpoints and requires fresh output paths.

## Folded separation for a normalized close triple

Assume the checked equalities `(x7,x8,x9) = (X-1,X,X+1)`.
For a coefficient vector `c`, let `a = (c1,...,c6)`,
`k = c7+c8+c9` and `d = c9-c7`. Its separation inequality becomes
`|a·(x1,...,x6)+kX+d| ≥ 1`. Group by `(a,k)) modulo simultaneous
negation. For `|k| = 0,1,2,3`, the possible offsets are respectively
`{-2,-1,0,1,2}`, `{-2,-1,0,1,2}`, `{-1,0,1}` and `{0}`.
For a nonzero group, the open unit intervals centered at the negatives
of its offsets overlap consecutively and fill `(-T,T)`. Their
exclusion is exactly one disjunction `|a·(x1,...,x6)+kX| ≥ T`,
with `T = 3,3,2,1` respectively. In the zero group, all three nonzero
original vectors after sign normalization have integer offsets of
absolute value at least one. Thus the original 9,841 normalized
conditions are equivalent to 2,551 folded conditions under the two
equalities.

`sep_bb_fast.py --close-fold` proposes two-child splits using these
grouped forms. The standard-library certificate checker verifies both
equalities in the pinned model before accepting a folded split. It
reconstructs the two exact signed rows and checks path membership in
every Farkas leaf. The mode is scoped to the 49 close models.

```sh
python3 -B check_close_fold.py WORK/duty-models.json
```

This control enumerates all original vectors, verifies all 2,551 offset
sets and checks the equality rows in every model. It accepts a
mixed-format certificate for the archived C003 closure, rejects a
folded split on a wide model and rejects a folded leaf using the wrong
path. [Control log](logs/close-fold-controls.log)

The first folded C039 attempt used CPython 3.14.4 and the pinned
HiGHS/NumPy versions above. It reached the 90-second wall limit before a
terminal result. The process exited 124 and produced no certificate.
C039 remained open after this run. [Guarded run log](logs/C039-fold-run.log)

```sh
(
  ulimit -v 2500000
  export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
  nice -n 10 timeout 90s python3 -B sep_bb_fast.py WORK/duty-models.json C039 WORK/C039-fold.json.gz --close-fold --limit 45000 --strong 1
)
```

## Seven-coordinate close LP and certificate lift

For a close model with both signed rows for each terminal equality,
substitute `(x7,x8,x9) = (X-1,X,X+1)` in every source and path row.
A row `a·x ≤ b` becomes
`(a1,…,a6,a7+a8+a9)·(x1,…,x6,X) ≤ b+a7−a9`.
The resulting inequalities have precisely the feasible points of
the original model under the substitution.

Suppose a projected Farkas support has positive multipliers, and let
`A` and `B` be the sums of the original coefficients and right-hand
sides using those multipliers. Then `A1,…,A6=0`,
`A7+A8+A9=0` and `B+A7−A9<0`. Add signed multiples `−A7` of
`x7−x8 = −1` and `−A9` of `x9−x8 = 1`. Implement each signed
multiple with a nonnegative multiplier on the corresponding original
row. The new coefficient sum is zero and the new right-hand side is
`B+A7−A9<0`. This yields an ordinary nine-coordinate certificate
using at most two correction rows.

`sep_bb_fast.py --project-close` uses seven physical coordinates in the
warm-started elastic LP and in its exact rational support solves.
The elastic slack stays separate. The DFS evaluates its existing
separation or folded disjunctions on the expanded nine-coordinate
point, and lifts each exclusion leaf before serialization.
The independent checker and certificate format are unchanged.

```sh
python3 -B check_close_projection.py "$WORK/duty-models.json" --scratch "$WORK"
```

The exact control checked row substitution on all 2,624 rows of
the pinned close models. Stripping equality rows from the 1,771
archived C003 leaf supports and lifting them again required 1,819
corrections across both signs of both equalities. The independent
nine-coordinate checker reaccepted every leaf and rejected the
tree after one required equality correction was removed. This is a
replay control for a previously closed duty. The projected producer
also rechecked two empty slices on either side of its gap domain
and rejected projection on a wide model. [Control log](logs/close-projection-controls.log)

The guarded projected and folded search for C039 exited 124 after
60.06 seconds, with a peak RSS of 54,576 KiB and no certificate.
C039 remained open after this run. [Run receipt](logs/C039-projected-60s.log)
Replay with the pinned HiGHS and NumPy versions and a fresh output path.

```sh
(
  ulimit -v 2500000
  export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
  timeout 60s nice -n 10 python3 -B sep_bb_fast.py "$WORK/duty-models.json" C039 \
    "$WORK/C039-projected.json.gz" --project-close --close-fold --limit 45000 --strong 1
)
```

## Resume a bounded exact tree

Give the producer `--checkpoint FILE` and a cooperative `--seconds`
or `--limit` budget to save the exact leaves already completed. The
checkpoint records each branch with both signed children. Every
pending child has an explicit open marker. The checkpoint checker
reconstructs every row from the pinned duty and branch path and
rechecks the Farkas sums. Its receipt says `verified_checkpoint` and
reports the open-node count. The ordinary certificate checker and
the coverage ledger reject checkpoint headers.

Resume with `--resume OLD` and a fresh `--checkpoint NEW`. The
producer verifies the old file, checks its duty, slice, and
separation rule, and expands only nodes on its open frontier. The
earlier file remains available after a later bounded run. The
cooperative wall limit stops between LP nodes. Keep an external wall
guard with time for checker setup, one LP node, and file output.

```sh
(
  ulimit -v 2500000
  export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
  timeout 60s nice -n 10 python3 -B sep_bb_fast.py "$WORK/duty-models.json" C039 \
    "$WORK/C039.json.gz" --project-close --close-fold --seconds 35 \
    --checkpoint "$WORK/C039-part-1.json.gz"
)
python3 -I check_sep_bb.py "$WORK/duty-models.json" "$WORK/C039-part-1.json.gz" --checkpoint
```

When there are open nodes, repeat the producer command with
`--resume "$WORK/C039-part-1.json.gz"` and a new checkpoint filename.
Once the producer writes the ordinary `C039.json.gz`, run
`check_sep_bb.py` on it with its reported SHA-256.

The [exact controls](logs/sep-checkpoints-controls.log) preserve
all 31 leaves from one 64-node run and verify 60 leaves after the
second run. They reject a mismatched resume rule, a damaged Farkas
support, an invalid open marker, and a missing sibling. They also
reopen one archived C003 leaf, expand just that node, and check the
full 1,771-leaf ordinary certificate. Replay with
`python3 -B check_sep_checkpoints.py "$WORK/duty-models.json" "$WORK/resume-controls"`.

### Exact search prefix for C039

The prefix search uses at most two pinned source or established path
rows at a time. After the close projection, suppose their sum is
`d·u·z ≤ B` with `d > 0` and primitive direction `u`. For a folded
side requiring `g·u·z ≥ T`, the sum plus `d/g` times the side row
is a Farkas contradiction exactly when `gB < dT`. Retain the other
side and try the newly available row on the remaining frontier.
The ordinary lift adds the necessary signed terminal-equality rows.
Every exclusion is checked against the original nine-coordinate
duty and the exact path.

For C039, this produced 256 verified Farkas leaves in under one
second, leaving one open continuation. Nineteen exclusions used one
row and 237 used two, before adding the tested side and the equality
corrections. The [receipt](logs/exact-fold-seed.log) also records
independent checks of the 128-split C039 and C003 controls.

```sh
python3 -B seed_fold_checkpoint.py "$WORK/duty-models.json" C039 \
  "$WORK/C039-exact-seed-256.json.gz" --limit 256
python3 -I check_sep_bb.py "$WORK/duty-models.json" "$WORK/C039-exact-seed-256.json.gz" \
  949fbef3a1de5690a4cb85e883ff6553131df3fd93b232e1271d4f9a3d39fe56 --checkpoint
```

Use `--resume checkpoints/C039-exact-seed-256.json.gz` in the bounded
C039 producer command above to continue from the archived frontier.


The first seeded C039 resume expanded 9,296 nodes in its
35-second search window and added 4,638 exact Farkas leaves.
The independent checker verified all 4,894 leaves and counted
21 open nodes. The [receipt](logs/C039-seeded-pt1.log)
pins the input checkpoint, tools, source, and output hash.

```sh
python3 -I check_sep_bb.py "$WORK/duty-models.json" checkpoints/C039-seeded-pt1.json.gz \
  589ab11186cbbbf00017a4f30d9787aa27b12ec600e02c9c7764d8c6fa7040a6 --checkpoint
```

For the next guarded search, pass
`--resume checkpoints/C039-seeded-pt1.json.gz` and a fresh output
checkpoint to the command above.


The second 35-second pass expanded 11,508 nodes from that
checkpoint and added 5,756 exact Farkas leaves. The separate
checker accepted all 10,650 leaves and counted 17 open nodes.
The [receipt](logs/C039-seeded-pt2.log) pins the input, command,
and output SHA-256. For the next guarded pass, set
`--resume checkpoints/C039-seeded-pt2.json.gz` and use a fresh
output path.

```sh
python3 -I check_sep_bb.py "$WORK/duty-models.json" checkpoints/C039-seeded-pt2.json.gz \
  57d4622e3b2b35fd1c6d328ca2c09370cf10fc61d551f6cbfd1db054de40d2a1 --checkpoint
```

### C039 closure

The third guarded run exhausted the 17 remaining nodes from the
second checkpoint. The producer added 3,043 exact leaves in
14.3 seconds of search and wrote the ordinary unsliced certificate
`certs/C039.json.gz`. The independent checker verified its full
13,693-leaf tree and the certificate is included in `certs/SHA256SUMS`.
The [closure receipt](logs/C039-closed.log) pins the earlier checkpoint,
producer, checker, and both exit codes.

```sh
python3 -I check_sep_bb.py "$WORK/duty-models.json" certs/C039.json.gz \
  361afaf3318a1e6b328ec4c725888ebf83e174a78c020d6f789b00028f023ab8
python3 -B check_c039_coverage.py "$WORK/duty-models.json"
```

The [current coverage receipt](logs/C039-coverage.log) binds that
independent replay to the previously verified 15-certificate ledger.
It gives **16 closed branch models and 16 closed original duties**.
The open cases are 33 close duties and 122 wide duties with
244 open branch models, for 155 original duties and 277 branch models.
Both wide branches of C039's orientation remain open. All 122
orientations are unresolved, and the bounds remain 149–161.

## Replay

```sh
python3 -I build_duty_models.py \
  ../../rank-cuts-below-150/reflected-wide-bands/exact-reflected-replay.tar.gz \
  ../../rank-cuts-below-150/close-triple-slot-grammar/close-triple-replay.tar.gz duty-models.json
python3 -I check_sep_bb.py duty-models.json certs/C003.json.gz
python3 -I tamper_sep.py duty-models.json certs/C003.json.gz
# regenerate a certificate (scipy==1.17.0, numpy==2.4.3):
python3 sep_bb.py duty-models.json C003 C003.json.gz
```

### First low45 checkpoint for orientation 039

The resumable producer ran against the complete `W039-low45`
branch model with a 35-second work cap. It reached 6,529 exact
Farkas leaves. The independent checker replayed them all and found
23 open nodes. The branch remains open, as does the other wide
branch `W039-high6`. The 149–161 bounds are unchanged.

```sh
python3 -I check_sep_bb.py "$WORK/duty-models.json" checkpoints/W039-low45-pt1.json.gz \
  c5e4ba48f49071bbac9a6c2aa2c6c1d8bd641220808917a767867a493446a39d --checkpoint
(ulimit -v 2500000; timeout 60 nice -n 10 python3 -B sep_bb_fast.py \
  "$WORK/duty-models.json" W039-low45 "$WORK/W039-low45-certificate.json.gz" \
  --seconds 35 --strong 1 --resume checkpoints/W039-low45-pt1.json.gz \
  --checkpoint "$WORK/W039-low45-pt2.json.gz")
```

The [replay receipt](logs/W039-low45-pt1.log) pins the model,
programs, tools, and partial archive.

### Second low45 checkpoint for orientation 039

The resume expanded 25,906 nodes and added 12,960 exact Farkas
leaves in its 42-second search window. Its outer 60-second guard
returned normally after 53.83 seconds. The independent checker
accepted all **19,489 leaves** and counted **9 open nodes**.
The low45 branch remains open, so the coverage ledger and
149–161 bounds are unchanged.

```sh
python3 -I check_sep_bb.py "$WORK/duty-models.json" checkpoints/W039-low45-pt2.json.gz \
  f407ed471afa449d7d7a61a48d58a4fecfdfd8464c3175f77ee9ab2a836c0532 --checkpoint
(ulimit -v 2500000; timeout 60 nice -n 10 python3 -B sep_bb_fast.py \
  "$WORK/duty-models.json" W039-low45 "$WORK/W039-low45-pt3-certificate.json.gz" \
  --seconds 35 --strong 1 --limit 45000 --resume checkpoints/W039-low45-pt2.json.gz \
  --checkpoint "$WORK/W039-low45-pt3.json.gz")
```

The [replay receipt](logs/W039-low45-pt2.log) pins the input,
tool and source versions, the output hash, and both exit codes.

### Third low45 checkpoint for orientation 039

The next guarded resume expanded 21,698 nodes and added 10,842
Farkas leaves. Its 35-second search window ended at the
cooperative time limit. The independent checker accepted all
**30,331 leaves** and counted **23 open nodes**. The resumed
search branched at a shallower part of the tree, increasing
the explicit frontier while excluding new paths. The low45
branch remains open and the bounds stay 149–161.

```sh
python3 -I check_sep_bb.py "$WORK/duty-models.json" checkpoints/W039-low45-pt3.json.gz \
  cadc1d72aa745c42643c4cd7a505e819dace0a5067db3f94ae2b4ce6f5298e8c --checkpoint
(ulimit -v 2500000; timeout 60 nice -n 10 python3 -B sep_bb_fast.py \
  "$WORK/duty-models.json" W039-low45 "$WORK/W039-low45-pt4-certificate.json.gz" \
  --seconds 30 --strong 1 --limit 45000 --resume checkpoints/W039-low45-pt3.json.gz \
  --checkpoint "$WORK/W039-low45-pt4.json.gz")
```

See the [guarded run and independent checker receipt](logs/W039-low45-pt3.log).

### Fourth low45 checkpoint for orientation 039

The 30-second resume expanded 30,175 nodes and added 15,086
exact Farkas leaves. The producer exited normally after 43.50
seconds including initialization and output. The separate exact
checker verified all **45,417 leaves** and counted **26 open
nodes**. This is a frontier for the unsliced low45 branch.
The remaining open branch leaves the 149–161 bounds unchanged.

```sh
python3 -I check_sep_bb.py "$WORK/duty-models.json" checkpoints/W039-low45-pt4.json.gz \
  f1abedb81e6d090e69b52cecc6b99da85c11df3a5268911717318c918571997e --checkpoint
(ulimit -v 2500000; timeout 60 nice -n 10 python3 -B sep_bb_fast.py \
  "$WORK/duty-models.json" W039-low45 "$WORK/W039-low45-pt5-certificate.json.gz" \
  --seconds 25 --strong 1 --limit 45000 --resume checkpoints/W039-low45-pt4.json.gz \
  --checkpoint "$WORK/W039-low45-pt5.json.gz")
```

See the [guarded run and independent checker receipt](logs/W039-low45-pt4.log).

## Eight-coordinate folded wide search

Both signed source rows for `x9 − x8 = 1` occur in every pinned
low45 and high6 model. Put `z = (x1,…,x8)`. The substitution
turns `a·x ≤ b` into
`(a1,…,a7,a8+a9)·z ≤ b−a9`. For a nine-coordinate
separation form `c` this gives
`|u·z+d| ≥ 1`, with
`u = (c1,…,c7,c8+c9)` and `d = c9`.

Group by `u` modulo simultaneous sign reversal of `(u,d)`.
For fixed nonzero signed `u`, write `k = u8`. The permitted
offsets follow by taking pairs in `{−1,0,1}²` of sum `k`.
Their forbidden open intervals `(−1−d,1−d)` overlap
consecutively. Excluding their union gives the closed sides
`u·z ≤ L` or `u·z ≥ U` in the following table.

| k | Offsets d | Forbidden open interval |
| ---: | --- | --- |
| −2 | −1 | (0, 2) |
| −1 | −1, 0 | (−1, 2) |
| 0 | −1, 0, 1 | (−2, 2) |
| 1 | 0, 1 | (−2, 1) |
| 2 | 1 | (−2, 0) |

The one zero projection has absolute offset one and holds
automatically. Thus all 9,841 normalized original forms reduce
exactly to 5,467 nonconstant grouped disjunctions and that
constant case.

For a positive projected Farkas support, let `A,B` be the
coefficient and right-hand-side sums taken in the original
coordinates. Then `A1=…=A7=0`, `A8+A9=0` and `B−A9<0`.
Add `−A9` times `x9−x8=1` using the appropriate signed
source row and a positive multiplier. The resulting
nine-coordinate support has zero coefficient sum and
right-hand side `B−A9<0`.

Use `--wide-fold` to enable both the eight-coordinate LP
and the grouped branching rule. It can resume a legacy
separation checkpoint for the same wide duty and slice.
Already checked leaves and legacy split rows stay in the
tree. New split rows use the grouped rule. The independent
checker validates every path and sums every Farkas support
in nine coordinates.

```sh
python3 -B check_wide_fold.py "$WORK/duty-models.json" --scratch "$WORK/wide-fold-controls"
```

The [controls](logs/wide-fold-controls.log) exhaust the original
forms, check 11,616 source-row substitutions and both lift signs
in all 244 wide models, and replay a mixed tree of 491 leaves.
They reject a changed grouped path sign. The legacy close
controls still replay the known 1,771-leaf certificate after
reopening and rechecking a single leaf.

### Same-frontier benchmark on W039-low45

Both modes resumed the same pinned pt4 tree with 45,417 checked
leaves and 26 open nodes. They used 4,096 new nodes, strong parameter
one, a 25-second cooperative limit, the same solver versions, and
the same outer guard, thread and memory settings.

| Mode | Search time | Producer wall time | New exact leaves | Verified total | Open |
| --- | ---: | ---: | ---: | ---: | ---: |
| Nine-variable separation | 6.4 s | 32.64 s | 2,052 | 47,469 | 18 |
| Eight-variable folding | 5.0 s | 26.45 s | 2,056 | 47,473 | 10 |

The search phase took 22% less wall time with folding in this run.
Both ordinary paths and grouped paths were checked exactly. The
frontiers use different disjunctions, so their open-node counts
do not establish relative remaining work or predict closure.
Both searches stopped at the node cap. The independent checker
verified the full partial tree for each mode, with wall times
25.64 and 22.45 seconds respectively.

The [benchmark receipt](logs/W039-wide-benchmark.log) pins both
commands and both output hashes. The selected mixed tree is
archived at `checkpoints/W039-low45-wide-pt5.json.gz`.

```sh
python3 -I check_sep_bb.py "$WORK/duty-models.json" checkpoints/W039-low45-wide-pt5.json.gz \
  88f26e661130ecce10c74ab1515624c1111eecdaf9cc62c2a4d3ac7daa6aedef --checkpoint
(ulimit -v 2500000; timeout 60 nice -n 10 python3 -B sep_bb_fast.py \
  "$WORK/duty-models.json" W039-low45 "$WORK/W039-low45-wide-pt6-certificate.json.gz" \
  --wide-fold --seconds 25 --strong 1 --limit 45000 \
  --resume checkpoints/W039-low45-wide-pt5.json.gz \
  --checkpoint "$WORK/W039-low45-wide-pt6.json.gz")
```

### Further eight-variable W039-low45 resume

The next 25-second search expanded 22,113 nodes from wide pt5 and
added 11,053 exact Farkas leaves. The producer exited normally at
55.45 seconds wall time within the 60-second guard. The independent
checker replayed all **58,526 leaves** and counted **17 open nodes**
in 22.71 seconds. The branch remains open and the bounds stay
149–161. [Pinned receipt](logs/W039-low45-wide-pt6.log)

```sh
python3 -I check_sep_bb.py "$WORK/duty-models.json" checkpoints/W039-low45-wide-pt6.json.gz \
  30b71c9c0dc525d047193654e5146189a5d08a9b22e2095214369e4b2bd85601 --checkpoint
(ulimit -v 2500000; timeout 60 nice -n 10 python3 -B sep_bb_fast.py \
  "$WORK/duty-models.json" W039-low45 "$WORK/W039-low45-wide-pt7-certificate.json.gz" \
  --wide-fold --seconds 20 --strong 1 --limit 45000 \
  --resume checkpoints/W039-low45-wide-pt6.json.gz \
  --checkpoint "$WORK/W039-low45-wide-pt7.json.gz")
```


### Exact integer replay

For a certificate row written as the integer vector and right-hand
side \(R_i\) divided by a positive integer \(d_i\), and a Farkas
multiplier \(p_i/q_i>0\), the row's contribution is
\(p_i R_i/(q_i d_i)\). Multiplying the sum by the common positive
denominator \(\operatorname{lcm}_i(q_i d_i)\) preserves both a zero
coefficient sum and a strictly negative right-hand side. The
checker forms this integer sum after the existing source and
path checks. The producer still searches with HiGHS.

On the pinned mixed wide pt6 tree, the original rational and new
integer checkers gave byte-identical receipts for all 58,526
leaves and 17 open nodes. Under the same serial guard and Python
3.14.4, the wall times were 24.05 and 12.06 seconds, respectively.
The comparison also replays a genuine folded path with equivalent
positively rescaled multipliers, then challenges both checkers
with a wrong branch sign, an invalid source key, a changed
multiplier, and a zero multiplier.
[Pinned comparison](logs/integer-support-controls.log)

```sh
# Run from this directory. WORK is scratch with the pinned duty-models.json.
mkdir -p "$WORK/reference"
git show bb26f81247930b67a02834ff2930f31900ce722f:nine-separated-subset-sums/verification/integer-gap/duty-models/check_sep_bb.py > "$WORK/reference/check_sep_bb.py"
cp close_fold.py wide_fold.py "$WORK/reference/"
for checker in "$WORK/reference/check_sep_bb.py" check_sep_bb.py; do
  (ulimit -v 2500000; timeout 60s nice -n 10 python3 -I "$checker" \
    "$WORK/duty-models.json" checkpoints/W039-low45-wide-pt6.json.gz \
    30b71c9c0dc525d047193654e5146189a5d08a9b22e2095214369e4b2bd85601 --checkpoint)
done
(ulimit -v 2500000; timeout 30s nice -n 10 python3 -B check_integer_support.py \
  "$WORK/duty-models.json" checkpoints/W039-low45-wide-pt6.json.gz \
  "$WORK/reference/check_sep_bb.py" "$WORK/integer-controls")
```


### W039-low45 after integer replay optimization

A 35-second search from mixed wide pt6 expanded 31,332 nodes and
added 15,662 Farkas leaves. The producer exited normally after
56.45 seconds under the 60-second guard. A separate exact checker
process replayed the resulting mixed tree in 18.04 seconds.
It verified **74,188 leaves** and counted **25 open nodes**.
The ledger remains at 16 closed original duties and 16 closed
branch models. All 122 orientations remain unresolved, and
the bounds remain 149–161. [Pinned receipt](logs/W039-low45-wide-pt7.log)

```sh
python3 -I check_sep_bb.py "$WORK/duty-models.json" checkpoints/W039-low45-wide-pt7.json.gz \
  6ce85fcad0af366b313da839882bc11613f892838f3cb2535d449c33afa4dd3c --checkpoint
(ulimit -v 2500000; timeout 60s nice -n 10 python3 -B sep_bb_fast.py \
  "$WORK/duty-models.json" W039-low45 "$WORK/W039-low45-wide-pt8-certificate.json.gz" \
  --wide-fold --seconds 28 --strong 1 --limit 45000 \
  --resume checkpoints/W039-low45-wide-pt7.json.gz \
  --checkpoint "$WORK/W039-low45-wide-pt8.json.gz")
```


### Eighth W039-low45 checkpoint

A 28-second search from mixed wide pt7 expanded 41,071 nodes and
added 20,539 Farkas leaves. The producer exited with code 0 after
43.16 seconds. A separate exact replay verified **94,727 leaves**
and counted **18 open nodes** in 15.49 seconds. W039-low45 and
its orientation remain open, and the bounds remain 149–161.
[Pinned receipt](logs/W039-low45-wide-pt8.log)

```sh
python3 -I check_sep_bb.py "$WORK/duty-models.json" checkpoints/W039-low45-wide-pt8.json.gz \
  a35d61a749229d527982d191a995f653cd80b30c34bed46bab45fe178f281053 --checkpoint
(ulimit -v 2500000; timeout 60s nice -n 10 python3 -B sep_bb_fast.py \
  "$WORK/duty-models.json" W039-low45 "$WORK/W039-low45-wide-pt9-certificate.json.gz" \
  --wide-fold --seconds 27 --strong 1 --limit 45000 \
  --resume checkpoints/W039-low45-wide-pt8.json.gz \
  --checkpoint "$WORK/W039-low45-wide-pt9.json.gz")
```


### Exact support arithmetic in the producer

Bareiss elimination leaves an integer triangular block with nonzero
diagonal. The absolute determinant of that block is a common
denominator for its unique solution by Cramer's rule. The producer
therefore back-substitutes integer numerators, checks that each
division is exact, and forms the same rational multipliers as before.
It checks the support on the integer rows by clearing multiplier
denominators. The independent certificate checker is unchanged.

The old and new producer routines gave identical exact multipliers
on all 1,771 C003 supports and all 491 projected supports from
the mixed W039-low45 control. On pinned Linux Python 3.14.4,
isolated support arithmetic took 0.7032 and 0.2226 seconds for
C003 and 0.2425 and 0.0724 seconds for the wide control. Seven
synthetic inputs exercised the empty, dependent, insufficient, and
accepting support cases. Positive rational rescaling passed, and
a negative or altered weight failed. The 9-node and 1,024-node
producer smoke runs reproduced the original archives byte for
byte. Exact replay of the latter found 491 leaves and 52 open
nodes. These measurements cover the controls and do not measure
end-to-end speed on the large checkpoint.
[Pinned receipt](logs/producer-support-arithmetic.log)

```sh
# Stage the old source with Git from the host worktree if its .git path is Windows-only.
git show 849f1ef75c644d1eb82866bf5a424e9ab9a8d05e:nine-separated-subset-sums/verification/integer-gap/duty-models/sep_bb_fast.py > "$WORK/support-reference-sep_bb_fast.py"
(ulimit -v 2500000; timeout 20s nice -n 10 python3 -B check_wide_fold.py \
  "$WORK/duty-models.json" --scratch "$WORK/wide-support-arithmetic-controls")
(ulimit -v 2500000; timeout 10s nice -n 10 python3 -B check_producer_support.py \
  "$WORK/duty-models.json" "$WORK/wide-support-arithmetic-controls/mixed.json.gz" \
  "$WORK/support-reference-sep_bb_fast.py")
```


### Ninth W039-low45 checkpoint

The integer-support producer ran from mixed wide pt8 for 27
seconds and expanded 34,831 nodes. It added 17,420 Farkas
leaves and exited normally at 50.27 seconds within the
60-second guard. The separate exact replay took 15.36 seconds,
verified **112,147 leaves**, and counted **9 open nodes**.
W039-low45 and its orientation remain open. The bounds remain
149–161. [Pinned receipt](logs/W039-low45-wide-pt9.log)

```sh
python3 -I check_sep_bb.py "$WORK/duty-models.json" checkpoints/W039-low45-wide-pt9.json.gz \
  e736dc9f134d880315f3ee0256349c9ef8a1c60401cae2594ec7baa532e70f09 --checkpoint
(ulimit -v 2500000; timeout 60s nice -n 10 python3 -B sep_bb_fast.py \
  "$WORK/duty-models.json" W039-low45 "$WORK/W039-low45-wide-pt10-certificate.json.gz" \
  --wide-fold --seconds 25 --strong 1 --limit 45000 \
  --resume checkpoints/W039-low45-wide-pt9.json.gz \
  --checkpoint "$WORK/W039-low45-wide-pt10.json.gz")
```


### Tenth W039-low45 checkpoint

From mixed wide pt9 the producer expanded 33,143 nodes and added
16,555 Farkas leaves. It exited in 51.65 seconds under the
60-second guard. The separate exact replay verified **128,702
leaves** in 17.35 seconds and counted **42 open nodes**. Expanding
an open subtree can grow the frontier while establishing new exact
closures within it. Both W039 wide branches remain open and the
bounds remain 149–161. [Pinned receipt](logs/W039-low45-wide-pt10.log)

```sh
python3 -I check_sep_bb.py "$WORK/duty-models.json" checkpoints/W039-low45-wide-pt10.json.gz \
  01116747f8478ad73dd899ec2c89caeb5625543771d02dd556ef087426621de8 --checkpoint
(ulimit -v 2500000; timeout 60s nice -n 10 python3 -B sep_bb_fast.py \
  "$WORK/duty-models.json" W039-low45 "$WORK/W039-low45-wide-pt11-certificate.json.gz" \
  --wide-fold --seconds 20 --strong 1 --limit 45000 \
  --resume checkpoints/W039-low45-wide-pt10.json.gz \
  --checkpoint "$WORK/W039-low45-wide-pt11.json.gz")
```


## W039-high6 pilot on e in [6,7]

For orientation `-+----+++`, the model `W039-high6` has
`6 ≤ e = x8 − x7 ≤ 61`. The pilot adds both inclusive
constraints `6 ≤ e ≤ 7`, keeps the model's top-pair equality
`x9 = x8 + 1`, and uses the eight-variable folded producer.
The producer expanded 51,332 nodes in 44 seconds and exited
normally after 47.18 seconds. The independent replay verified
**25,641 Farkas leaves** and **51 open nodes** in 5.87 seconds.

This is a partial tree on `[6,7]`. The coverage ledger still
has an empty certified interval set for W039-high6. A complete
slice certificate would cover just `[6,7]`; the remaining
range would be `(7,61]`. The W039-low45 checkpoint and the
149–161 bounds are unchanged. [Pinned receipt](logs/W039-high6-e6-7.log)

```sh
python3 -I check_sep_bb.py "$WORK/duty-models.json" checkpoints/W039-high6-e6-7-pt1.json.gz \
  e3f077c3c6458eaf93df682ebf668b663e1b39a3fc959c1eb7be2f329c69763b --checkpoint
(ulimit -v 2500000; timeout 60s nice -n 10 python3 -B sep_bb_fast.py \
  "$WORK/duty-models.json" W039-high6 "$WORK/W039-high6-e6-7.json.gz" \
  --wide-fold --slice 6 7 --seconds 32 --strong 1 --limit 65000 \
  --resume checkpoints/W039-high6-e6-7-pt1.json.gz \
  --checkpoint "$WORK/W039-high6-e6-7-pt2.json.gz")
```
