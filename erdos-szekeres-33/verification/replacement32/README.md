# Two insertions after deleting point 15 of the 32-point witness

There is no set of 33 planar points in general position with strictly
increasing first coordinates, no convex heptagon, and the following
ordered triple signs. Delete point 15 from the canonical 32-point
witness. After discarding final positions 15 and 16 from the hypothetical
33-point set, the remaining ordered 31 points have the same sorted triple
signs as the retained witness. All indices are zero-based. The restriction
fixes only the retained signs, so the retained coordinates may vary.

This is a restricted written geometric reduction and independently
checked UNSAT certificate. It excludes one two-insertion slice.
The 33-point problem and other deletion/insertion patterns remain open.

## Encoding

For each sorted triple that touches either new position, add a free
orientation bit. Fix the other sorted triples by exact determinants of
the retained witness. For each four-set touching a new point, add a
bit that indicates the set is nonconvex. Specialize the
[compact sorted signotope clauses](../extension32/signotope_cnf.py)
using the fixed triple signs. Every actual point configuration obeys
these local clauses by the strict sorted signotope rule and four-set
parity.

A seven-set whose retained points are already nonconvex needs no
clause, since convex position is hereditary. For each old convex
five-set, append the clause asserting a nonconvex unknown four-set
after adjoining both new points. For each old convex six-set, append
such a clause separately for adjoining each new point. A seven-set
of retained points cannot be convex, as verified independently below.
A geometric counterexample would therefore satisfy every row.

The stage produces 961 free orientation bits, 9,455 nonconvexity
bits, 57,660 local clauses and 108,648 seven-set clauses. The
independent exact C++ hull checker enumerated all retained five-,
six-, and seven-subsets. It counted 42,618 convex five-sets, 33,015
convex six-sets and zero convex seven-sets. The 32-point control
still counted 39,648 convex six-sets and zero convex seven-sets.

Kissat 4.0.4 reported UNSAT in 1.67 seconds. The original DRAT
checker verified its proof and produced LRAT. Its separate
`lrat-check` utility independently verified the LRAT against the
same ordered input. The scope depends on the written input mapping
above. This input mapping and certificate have no Lean audit.

## Exact replay

Use CPython 3.14.4, Ubuntu C++ 15.2.0, and DRAT-trim at
`2e3b2dc0ecf938addbd779d42877b6ed69d9a985`. The Kissat release used
commit `8af8e56f174b778aef3aa45af9f739b2a5f492c2`, binary SHA-256
`bcfe2d809b9870d68f407a59e946ba8f4e6d6e25be827139870e6a38c1b98021`.
The stage hashes the witness after normalizing CRLF to LF so the
same checked input is produced from Windows or Linux checkouts.

From this directory, set the tool variables to the pinned executables:

```sh
OUT="$(mktemp -d)"
python3 stage.py ../extension32/points.csv 15 15 16 "$OUT/instance.cnf"
g++ -std=c++17 -O2 ../extension32/witness_hull_check.cpp -o "$OUT/hull"
"$OUT/hull" ../extension32/points.csv 15
gzip -dc replace15-15-16.drat.gz > "$OUT/instance.drat"
"$DRAT_TRIM" "$OUT/instance.cnf" "$OUT/instance.drat" -L "$OUT/instance.lrat"
"$LRAT_CHECK" "$OUT/instance.cnf" "$OUT/instance.lrat"
```

The optional solver reproduction uses this command, with exit 20
for UNSAT:

```sh
timeout 40 nice -n 10 "$KISSAT" --unsat "$OUT/instance.cnf" "$OUT/rebuilt.drat"
```

| Artifact | SHA-256 |
|---|---|
| Canonical LF witness | `f72c754dbfddf61cf8382ba00a2652a82bcb083b4d75fc56b2ef0bf361c124f3` |
| Exact ordered DIMACS | `99611b76cbc22b72c9029fbe4f2a729e6116eb16941b8d9f52f8a6bbb8c35819` |
| Packaged gzip | `ca38cd476c15f5b935bf199245b3e176885ce413385b09c5c2a08a97abb5bdf8` |
| Original DRAT | `7c32530a6b7fe67042cf1b1b3f77907764d491d34963068309ca0d72ecf0e257` |
| Verified LRAT | `8d74b2bc8e28ca8f86d693725ce117f5fbb5a1fe31369ff23a553aa40000b130` |
| DRAT checker binary | `463a21fd1b8214280c55dfc32c4faf845c765cf98d54334e5d01c8c09bd76cef` |
| LRAT checker binary | `d6829f281eb859be83cabdc9d0ac3f265589bbccc6f3cf46a38c8441c7c701c6` |

The [replay record](replay-output.txt) includes stage, hull, solver,
and checker output. The next slot in this restricted search can
be staged with `python3 stage.py ../extension32/points.csv 15 14 16 "$OUT/next.cnf"`.

## Restricted slice after deleting the first witness point

Delete zero-based witness point 0. Consider 33 points in general
position with distinct first coordinates, sorted by that coordinate.
If their final positions 2 through 32 have the same triple
orientations as the retained 31-point witness in order, they contain
a convex heptagon. This covers insertions at final positions 0 and 1
and allows the retained coordinates to vary.

The written reduction produces a 10,416-variable, 157,472-clause
formula with SHA-256
`b95a52b5197b7b178611d086f4e9d41ad288f1a580fa5b10d3fdedb5f2427196`.
The independent integer hull checker counted 40,528 convex
pentagons, 29,642 convex hexagons and zero convex heptagons in the
retained witness. DRAT-trim accepted the archived trace, and the
separate LRAT checker accepted the converted certificate on the
exact same DIMACS. The other 527 slices for this deletion and the
unrestricted target remain open.

```sh
python3 -B stage.py ../extension32/points.csv 0 0 1 "$OUT/leaf.cnf"
g++ -std=c++17 -O2 ../extension32/witness_hull_check.cpp -o "$OUT/hull"
"$OUT/hull" ../extension32/points.csv 0
gzip -dc replace0-0-1.drat.gz > "$OUT/leaf.drat"
"$DRAT_TRIM" "$OUT/leaf.cnf" "$OUT/leaf.drat" -L "$OUT/leaf.lrat"
"$LRAT_CHECK" "$OUT/leaf.cnf" "$OUT/leaf.lrat"
```

The [replay receipt](replay-delete0-0-1.log) pins the tools, source,
input and certificate hashes. Change the three indices to
`0 0 2` to stage the next slice.

### Bytewise transport control for deletion 12

For sorted 33-point configurations in general position, fixing positions
other than 15 and 16 to the ordered signs of witness deletion 12 forces a
convex heptagon. The two exact staging runs for deletion 12 and deletion 15
at positions `(15,16)` produced byte-identical DIMACS files. The regenerated
input has 10,416 variables and 166,308 clauses and matches the original
SHA-256 `99611b76cbc22b72c9029fbe4f2a729e6116eb16941b8d9f52f8a6bbb8c35819`.
DRAT-trim accepted the archived deletion-15 proof on the fresh deletion-12
input. The separate LRAT checker accepted the converted proof on the same
input. This checks the input transport in one of the 528 slices of the
existing full class.

From the `replacement32` directory, with the pinned executables and a
fresh scratch directory `OUT`:

```sh
(ulimit -v 2500000
timeout 45 nice -n 10 python3 -B stage.py ../extension32/points.csv 15 15 16 "$OUT/delete15.cnf" &&
timeout 45 nice -n 10 python3 -B stage.py ../extension32/points.csv 12 15 16 "$OUT/delete12.cnf" &&
cmp "$OUT/delete15.cnf" "$OUT/delete12.cnf" &&
gzip -dc replace15-15-16.drat.gz > "$OUT/archive.drat" &&
timeout 35 nice -n 10 "$DRAT_TRIM" "$OUT/delete12.cnf" "$OUT/archive.drat" -L "$OUT/delete12.lrat" &&
timeout 35 nice -n 10 "$LRAT_CHECK" "$OUT/delete12.cnf" "$OUT/delete12.lrat")
```

The initial 35-second stage stopped while writing its DIMACS file.
A one-write-per-row serializer preserved the exact ordered bytes in
the completed retry. The [combined log](../replacement32-sweep/deletion12-transport.log)
records both runs, input and tool hashes, and the two checker verdicts.
