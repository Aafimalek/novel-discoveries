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

Use case 16 or 17 and its corresponding input files for the remaining
replays. Each `CnnGeometryCore` module is independent of the refutation and
compiles before the final `CnnLinked` module. The final unit imports
`CnnKernelTerminal` and checks exact formula equality, the no-model
theorem, and the diagram exclusion. Use Lean 4.36.0 and the pinned Mathlib
build in the C14 continuation. Each final theorem has a separate axiom print.

## Checked progress

The pinned staging and independent arithmetic replay covered every listed
row for all three cases. Lean checked the four transport lemmas and the
first four C15 geometry bands with warnings treated as errors. The
case-wide geometry compilation and terminal links are pending.
