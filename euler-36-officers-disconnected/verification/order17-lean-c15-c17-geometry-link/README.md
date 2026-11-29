# C15–C17 geometry-to-core replay

| Case | Diagram codes | Raw core rows |
|---|---|---:|
| C15 | `[111,1012,2203,3310]` | 10,532 |
| C16 | `[111,1012,2203,3320]` | 9,898 |
| C17 | `[111,1022,2203,3330]` | 11,501 |

The generator pins the original and extracted core DIMACS files by SHA-256.
It selects an ordered geometry clause for each raw row using the signed
multiset, then independently replays the arithmetic for every selected
geometry witness. It preserves solver row IDs and raw literal order.

Lean proves the transport using `SatGeometryTransport.holdsRaw`. Given a
literally satisfied signed number in a geometry row, a checked coverage
assertion transfers that number to the raw solver clause. Every generated
leaf proves its own geometry membership and, where literal order differs,
its own coverage assertion. The balanced core formula uses the same midpoint
partition and literal constructors as Mathlib's `Sat.buildConj`.

## Replay

Use the [C14 continuation](../order17-lean-c14-archived-first627/CONTINUATION.md)
to generate the original CNF and extracted core inputs. The packed C14
geometry dependencies can be reused. Add `--stage-dependencies` to stage
them in the new build directory for a clean rebuild.

```sh
python3 stage-geometry.py 15 /tmp/c14-c17/c15.cnf /tmp/c14-c17/c15.core.cnf /tmp/c15-geometry
cd /tmp/c15-geometry
export LEAN_PATH="$PWD:$C14_GEOMETRY_LIB:$C15_TERMINAL_LIB:$LEAN_PATH"
while IFS= read -r file; do
  timeout 155 "$LEAN_BIN" -j1 -M2450 -DwarningAsError=true -R "$PWD" \
    -o "${file%.lean}.olean" "$file" || exit $?
done < build-order.txt
```

Use case 16 or 17 and its corresponding input files for the other replays.
The checked C16 configuration uses `--fast-support`. Each `CnnGeometryCore`
module is independent of the refutation and compiles before the final
`CnnLinked` module. The final unit imports
`CnnKernelTerminal` and checks exact formula equality, the no-model
theorem, and the diagram exclusion. Use Lean 4.36.0 and the pinned Mathlib
build in the C14 continuation. Each final theorem has a separate axiom print.

`stage-geometry.py --fast-support` uses structural list-membership lemmas
for the backward row, the forward rows, and the three kinds of sequential
counter row. Each generated row must still prove exact equality with the
geometry recipe. The theorem for a raw row whose literal order differs
still checks coverage of the signed literals in Lean. The independently
replayed plan and the resulting ordered core are identical in both modes.

The audited composition in `ArchiveClosure.lean` takes the existing C14
link and explicit no-model hypotheses for C15, C16 and C17. It proves
that a linear, saturated size-17 design of minimum frequency two in
which every pair of degree-two labels in distinct coordinates is used
must have a numbered model in the listed thirteen earlier diagrams.
The final impossibility theorem also assumes a numbered exclusion for
each of those thirteen diagrams. To build the composition separately,
set `C14_LINK_PATH` to the completed C14 geometry, prefix and tail
object directories joined by colons, then run:

```sh
LEAN_PATH="$C14_LINK_PATH:$LEAN_PATH" "$LEAN_BIN" \
  -j1 -M2450 -DwarningAsError=true ArchiveClosure.lean
```

## Checked progress

The pinned staging and independent arithmetic replay covered every listed
row for all three cases. The 36-unit C15 build passed through the terminal
link. `LatinGap.PairEncoding.C15Linked.exactRawCore` checks equality with
the exact ordered solver core without any axioms. `C15Linked.noNumberedArchiveModel`
rules out a Boolean valuation satisfying all numbered clauses of
`[111,1012,2203,3310]`. `C15Linked.allUsed_geometry_except_c15` concludes
that a linear, saturated design of size 17 with minimum frequency two and
all pairs of degree-two labels used in distinct coordinates has a numbered
model on one of the other published all-used diagrams. The two exclusion
theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`.

For a second audit, run `AuditC15Geometry.lean` with the new geometry
directory, the C15 kernel directory, the C14 geometry dependencies, and
pinned Mathlib on `LEAN_PATH`. The fresh Linux import checked all three
statements and repeated the axiom reports. See `c15-linux-import-audit.log`,
`c15-geometry-build.log`, and `c15-geometry-receipts.jsonl`.

C16 independently passed all 37 build units. Both geometry staging modes
emitted the same signed witness plan, SHA-256
`a053d23222145ae57e36f799bb62e589e34fe9d3dbab27060b399a88a77d1a75`.
`LatinGap.PairEncoding.C16Linked.exactRawCore` is axiom-free.
`C16Linked.noNumberedArchiveModel` and
`C16Linked.allUsed_geometry_except_c16` exclude `[111,1012,2203,3320]`
under the same respective scopes as C15, using the three standard axioms
above. The fresh `AuditC16Geometry.lean` Linux import repeated the exact
statements and axiom checks. The combined C14–C16 import attempt exceeded
the 2,450 MB process budget. The individual C15 and C16 audits passed.

The five new support lemmas and conditional final-four composition also
passed strict builds. Their reports are in `support-geometry-audit.log` and
`archive-closure-audit.log`. The latter checks the exact thirteen-case
complement without any axioms. For C17, use `--fast-support --max-rows 768`.
The clean Linux build checked the first 11 of its 16 geometry bands, and
the independent arithmetic replay checked all 11,501 signed rows.
`c17-geometry-prefix.log` and `c17-geometry-prefix.sha256` record the
checkpoint. The final geometry link requires the complete C17 core
refutation.
