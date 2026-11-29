# C14 replay and recovery at the November handoff

The archive theorem target is `Euler.C14.Production.exactArchiveThrough9452`.
Its statement is `GoodBelow archivedGlobalCore rowAt 9452`. The exact sorted
8,825-clause core survives inside the first24 and first72 source packets and
matches SHA-256
`1250abf3c7bab4709e3c5d22c4c57b0beb833052bf308092690668e7346ceb50`.
The original sorted LRAT was reproduced byte for byte with `kissat --plain`
followed by `drat-trim -L`. Its SHA-256 is
`bc70268e380895a051d8a6c2b354a3af0dd39318d2e4595b321563d85257b101`.
The bundled `c14-sorted-original.lrat.gz` has SHA-256
`e68bd6b48290adbe65a453e0d9f73b0115700b34808b15fabaffe05e4ca014ff`.
The independent C checker accepted the complete 5,085-addition LRAT, and
the hash-guarded renderer recovered raw ID 11673 at dense slot 9452, with
580 hints and the half-open byte interval [286293, 289304).

```sh
bash recover-original.sh /tmp/c14-exact /path/to/kissat /path/to/drat-trim /path/to/lrat-check
python3 stage-archived-row.py /tmp/c14-exact/row11673/row11673.json /tmp/c14-11673
```

The 580-hint projection preserves the order and signed clause of every
live hint and renumbers only the local IDs. Against these explicit
premises the clean Lean theorem `Euler.C14.Production.archive11673_signed`
checks the exact 18-literal row and uses only `propext`. The
`archived-row.cnf` and `archived-row.lrat` digests are recorded with the
Lean replay. From this packet, with the pinned Mathlib libraries on
`LEAN_PATH`:

```sh
cp RupThroughDriver.lean C14Archive11673Local.lean /tmp/c14-11673/
export LEAN_PATH="/tmp/c14-11673:$LEAN_PATH"
"$LEAN_BIN" -j1 -M2450 -DwarningAsError=true -R /tmp/c14-11673 \
  -o /tmp/c14-11673/RupThroughDriver.olean /tmp/c14-11673/RupThroughDriver.lean
"$LEAN_BIN" -j1 -M2450 -DwarningAsError=true -R /tmp/c14-11673 \
  -o /tmp/c14-11673/C14Archive11673Local.olean /tmp/c14-11673/C14Archive11673Local.lean
```

## Rebuild both archived Lean endpoints

Use Python 3.12 or newer, Lean 4.36.0 commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, and the built Mathlib dependency
revisions in `orthogonal-latin-square-gap/lean/lake-manifest.json`.
From this directory:

```sh
python3 replay-archived628.py /tmp/c14-prefix --lean "$LEAN_BIN" \
  --manifest ../../../orthogonal-latin-square-gap/lean/lake-manifest.json \
  --packages "$MATHLIB_PACKAGES"
```

This builds the archived row directory and proof of the original rows
from the first nine groups of the pinned Lean source closure. It then
replays the first 628 additions from the exact archived LRAT, with its
deletions, and proves kernel equality of the two representations of the
sorted core. It binds each learned theorem to its ordered global slot and
composes the results in a balanced tree. The clean final check produced
both `Euler.C14.Production.exactArchiveThrough9452` and
`Euler.C14.Production.exactArchiveThrough9453`. Each audits to
`propext`, `Classical.choice`, and `Quot.sound`. The checked standalone
`archived11673Split` also proves `Slice base rowAt 9452 9453` for an
arbitrary base, using only `propext`.

The original per-source replay compiled 51 modules before switching
approaches. The grouped historical replay hit its 150-second limit on
group 9 (zero-indexed). That group passed on a 300-second retry. The
direct LRAT composition above uses the already clean groups 0–8 and
supplies the exact two production statements without replaying the
remaining historical proof bands. A separate one-piece attempt to
verify the complete exact LRAT timed out at 300 seconds. The independent
C result verifies unsatisfiability of the sorted core computationally.

## Continue from the 628th step

The smaller proof bands carry the verified prefix declarations into a fresh
Lean process and retain the same sorted-core constant. They process the
original LRAT in order, including deletions. The first eight 128-addition
bands compiled through raw ID 13023, each with `propext` only.
`Euler.C14.Production.exactArchiveThrough9837` and
`Euler.C14.Production.exactArchiveThrough10477` bind the first 384 and
1,024 additional declarations to the indexed archive. Each audits to
`propext`, `Classical.choice`, and `Quot.sound`. They cover 1,012 and
1,652 additions inclusive, ending at raw IDs 12120 and 13023.

```sh
python3 replay-tail.py /tmp/c14-prefix /tmp/c14-tail --lean "$LEAN_BIN" --max-bands 8
python3 replay-tail.py /tmp/c14-prefix /tmp/c14-tail --lean "$LEAN_BIN" --resume
```

Use pinned Mathlib on `LEAN_PATH`. To rebuild the additional indexed
theorem, copy `C14TailBind.lean` into `/tmp/c14-tail`, then add the tail,
the prefix and the prefix's generated `base/olean` to `LEAN_PATH` and run
Lean with `-j1 -M2450 -DwarningAsError=true` and an absolute source path.
The one-process full build, the 3,500-addition initial slice, and the
672-addition tail band timed out. The 128-addition bands were adopted
after those failures. All 35 tail bands subsequently compiled, completing
the exact 5,085-addition certificate. The named theorem
`Euler.Batch.C14Archive.coreUnsat` uses only `propext`. The terminal empty
clause is raw ID 17658.

The archived renderer can also be run directly on the recovered inputs.

```sh
python3 ../order17-lean-c14-next-generator/generate-polarity-row.py \
  /path/to/1.cnf /path/to/1.lrat /tmp/c14-original-11673 \
  --slot 9452 --raw-id 11673 --hint-count 580
```

The raw-11658 control was repeated from the first615 packet and reproduced
all 87 Lean files and the metadata byte for byte.

## Separate C14 certificate

This reconstruction uses the core and the checked-in signed content of all
5,085 learned clauses. It derives fresh hints by unit propagation in the
original dense clause order and retains only reasons on the chosen conflict
path. Its LRAT has consecutive IDs and no deletions. The ID for dense slot
9452 is 9453 and uses 712 hints. None of the archived hint order, raw IDs, or
deletion positions is inferred from this reconstruction.

```sh
bash replay-rederived.sh /tmp/c14-separate /path/to/lrat-check
"$LEAN_BIN" -j1 -M2000 --run ../VerifyLrat.lean /tmp/c14-separate separate
```

The independent C LRAT checker at commit
`2e3b2dc0ecf938addbd779d42877b6ed69d9a985` and the Lean standard-library
runtime checker both accepted the complete 5,085-step certificate from
the exact core through the empty clause. The separately named monolithic
kernel attempt `C14Rederived.lean`, using the unmodified C13
`EulerBatch.FactoredDriver`, was bounded to one thread, 2,450 MB and 300
seconds. The last receipt was at addition 3,825. It timed out before
emitting the terminal theorem or object. The separate slot-9452 lemma
`Euler.Batch.C14Rederived.dense9452_signed` compiled with `propext`
only against its 712 explicit ordered premises. This separate
certificate has no role in the archived prefix.

## Numbered cases and C14 geometry

Using `python-sat==1.8.dev24`, Kissat 4.0.4 commit
`8af8e56f174b778aef3aa45af9f739b2a5f492c2`, and the pinned DRAT-trim above:

```sh
bash replay-original-cases.sh /tmp/c14-c17 /path/to/kissat /path/to/drat-trim
bash replay-other-rup-cores.sh /tmp/c14-c17 /tmp/c15-c17-rup \
  /path/to/kissat /path/to/drat-trim /path/to/lrat-check
python3 stage-geometry.py /tmp/c14-c17/c14.cnf /tmp/c14-exact/1.cnf /tmp/c14-geometry \
  --core-module C14RawBand35
python3 stage-geometry-build.py /tmp/c14-geometry/split /tmp/c14-geometry-build --direct-core
```

The regenerated original CNF and binary DRAT hashes matched the published
manifests for C14, C15, C16, and C17. DRAT-trim independently accepted
each and emitted cores and LRAT streams, and the C LRAT checker accepted
all four. The historical sorted-core LRAT is the distinct C14 trace
produced in plain mode above.

The second command independently reverified pure RUP certificates for the
C15, C16 and C17 extracted cores, with 7,116, 8,374 and 40,172 additions.
It checks each core clause against the original signed clauses, comparing
literal multisets because DRAT-trim may permute literals. The pure RUP
certificates are ready for separate kernel replay. The first 128 additions
of all three also compiled in a fresh overlay with `propext` only. The
endpoints are raw IDs 12495, 11910 and 13550, respectively. Reproduce those
three checks with the pinned library paths:

```sh
python3 stage-other-prefixes.py /tmp/c14-c17 /tmp/c15-c17-rup /tmp/c15-c17-lean
BUILD=/tmp/c15-c17-lean
export LEAN_PATH="$BUILD:$LEAN_PATH"
for name in RupThroughDriver C15First128 C16First128 C17First128; do
  timeout 120 "$LEAN_BIN" -j1 -M2450 -DwarningAsError=true -R "$BUILD" \
    -o "$BUILD/$name.olean" "$BUILD/$name.lean" || exit $?
done
```

A second band for each case also compiled in separate processes. The
theorems `Euler.Batch.C15.through256`, `Euler.Batch.C16.through256`, and
`Euler.Batch.C17.through256` use only `propext`. The two new builds and
their exact input hashes are in `c16-c17-through256.log`. To reproduce
the second C16 band, run:

```sh
python3 stage-other-prefixes.py /tmp/c14-c17 /tmp/c15-c17-rup /tmp/c16-next --next-case 16
```

Use the same strict Lean command, with the previous prefix objects, the
new staging directory and pinned Mathlib on `LEAN_PATH`. Compile
`RupContinueDriver` and then `C16Next128`.

The geometry staging command recreated 8,825 exact ordered row witnesses
in the 60,248-clause C14 numbered formula and independently reevaluated
the signed row arithmetic. It generates C14 sources for the already
checked C13 split construction. The generated terminal theorem
`LatinGap.PairEncoding.C14Linked.allUsed_geometry_except_c14` proves
that a linear, saturated, size-17 design of minimum degree two with
every degree-two pair used must be represented by an all-used diagram
other than `[111,1012,2201,3320]`. Its clean build and fresh import
audit both passed with `propext`, `Classical.choice`, and `Quot.sound`.
The full Lean refutations for C15, C16 and C17 remain open.

The grouped geometry source layout updates four deprecated
conditional-rewrite names and removes the same unused simp argument
from two archived proofs. All 64 membership shards compiled in eight
groups. The theorem `LatinGap.PairEncoding.C14Linked.all_core_rows_local`
checks membership of every core row in the numbered geometry formula.
It audits to `propext`, `Classical.choice`, and `Quot.sound`.
`Euler.C14RawFactored.rows_match_checked_core` independently proves the
complete SAT formula equality with just `propext`. Its balanced input
identity `expected_matches_checked_core` has no axioms. The final link
uses the exact terminal certificate in `C14RawBand35` and confirms that
the full numbered C14 formula has no model. The geometry exclusion is
for this one diagram within the all-used family.

With the completed prefix and tail directories and pinned Mathlib on
`LEAN_PATH`, use the generated `build-order.txt`:

```sh
BUILD=/tmp/c14-geometry-build
export LEAN_PATH="$BUILD:/tmp/c14-prefix:/tmp/c14-tail:$LEAN_PATH"
while IFS= read -r f; do
  timeout 220 "$LEAN_BIN" -j1 -M2450 -DwarningAsError=true -R "$BUILD" \
    -o "$BUILD/${f%.lean}.olean" "$BUILD/$f" || exit $?
done < "$BUILD/build-order.txt"
```
