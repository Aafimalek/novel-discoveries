# Size 17, minimum frequency two: the eight hard formulas, checked by cake_lpr

This directory closes cases 3, 4 and 5 of the size-17 degree-two split. The proof has three
parts:

1. **Lean kernel.** Every design in these cases gives a Boolean model of one of 11 explicit
   clause lists. Three of them are refuted in the kernel. The remaining eight are the fields
   of the hypothesis `HardRefutations`. The conditional theorem is
   `LatinGap.Structure17.minTwo_seventeen_impossible_of_hard`.
2. **cake_lpr.** Each of the eight lists has no model. This is checked by `cake_lpr`, an LRAT/LPR
   checker verified in HOL4 and compiled by the verified CakeML compiler down to machine code.
3. **Hash identity.** The file that cake_lpr checks is the DIMACS rendering of the Lean list.
   The rendering is produced by Lean itself (`DumpHardCNF.lean`), and the SHA-256 of each
   rendered file equals the SHA-256 of the file in the cake_lpr log.

Kernel replay of these eight proofs is not practical on this machine: about 1.07·10⁹ LRAT hints
would need roughly 300 CPU-hours and more than 100 GB of `.olean` files
(`../order17-lean-two-groups/README.md`, section "Why the six remaining formulas are not yet
kernel-checked").

Evidence labels: **K** = kernel-checked Lean theorem (Lean 4.36.0 Linux `611c117b`,
`-DwarningAsError=true`, `#print axioms` exactly `propext, Classical.choice, Quot.sound`);
**C** = checked by cake_lpr on the hash-identified Lean rendering.

## The eight hypotheses

`HardRefutations` (`HardRefutations.lean`) is a `structure … : Prop` with eight fields. Each
field is `Refuted F := ¬ ∃ v : ℕ → Bool, ∀ c ∈ F, NumberedHolds v c` for an explicit list `F`.
There are no axioms, no `sorry` and no opaque constants.

| Field | Clause list `F` (Lean) | Case | Rows | Vars | SHA-256 of the Lean rendering |
|---|---|---|---|---|---|
| `highSame` | `highCNF .same` | 3, high profile | 68,706 | 10,678 | `2fe144c4946ca0463cb8a7005b57377a7aa12af30ac2442e7ba0f0a4f805b204` |
| `highCross1` | `highCNF .cross1` | 3, high profile | 68,706 | 10,678 | `68faaf2b05e45badc73babbc0ca34f3b06ec9a1541478cb0a3cac158b821257c` |
| `highCross2` | `highCNF .cross2` | 3, high profile | 68,706 | 10,678 | `a9beb73af847ec696ebfc48ee3b05c4f912eb3ac62690e6d30679063c1a03778` |
| `lowSame0` | `lowCNF .same .zero` | 3, low profile | 67,368 | 10,646 | `f1767fefbbc0394e254a1c5e846d2efa4ebc0f606f51d9b3a6d0a5ca8a54b708` |
| `lowCross10` | `lowCNF .cross1 .zero` | 3, low profile | 67,368 | 10,646 | `24300a7aa4f7e83b0e7a8c05ab14234911172150c9f629fabd7225b88e833139` |
| `lowCross20` | `lowCNF .cross2 .zero` | 3, low profile | 67,368 | 10,646 | `837db8a731ee2132f7aacf264fe2b133bc19d3365c39682d43420607ea6a8796` |
| `one` (`RefutedOne`) | `oneCNF` | 4, single overlap | 74,806 | 10,646 | `64d28a8a15f4b6aab5d85e9c003bed14659127ad522b9f8155b5987cc9ac1b60` |
| `zero` (`RefutedZero`) | `zeroCNF` | 5, zero overlap | 62,824 | 10,646 | `13b12a92c17b98960b714e6d8ec91396dc01b58f8eaaf10b675f0163709f86fc` |

The other three case-3 lists (`lowCNF δ .two`) are refuted in the kernel
(`TGLo{Same2,Cross12,Cross22}Linked.noNumberedModel`).

## Lean theorems

| Theorem | Module | Status |
|---|---|---|
| `Families.HardRefutations.refutedHard`: the six case-3 fields give `RefutedHard` | `HardRefutations` | **K** |
| `Families.no_design_single_overlap_of_refutation`: case 4 (`NoTwoOnOneSide`, `NoTwoSides`, one overlap) is impossible given `RefutedOne`, via `one_geometry_model` | `HardRefutations` | **K** |
| `Families.no_design_zero_overlap_of_refutation`: case 5 (`NoOverlap`, an unused low pair) is impossible given `RefutedZero`, via `zero_geometry_model` | `HardRefutations` | **K** |
| `Structure17.not_singleOverlapCase_of_refutation`, `not_zeroOverlapCase_of_refutation`: the same for the label-level cases `SingleOverlapCase D`, `ZeroOverlapCase D` of the split | `MinTwoHardConditional` | **K** |
| `Structure17.minTwo_cases_three_four_five_impossible_of_hard`: `¬ TwoGroupsCase D ∧ ¬ SingleOverlapCase D ∧ ¬ ZeroOverlapCase D` | `MinTwoHardConditional` | **K** |
| `Structure17.minTwo_seventeen_impossible_of_hard` (below) | `MinTwoHardConditional` | **K** |

```lean
theorem minTwo_seventeen_impossible_of_hard (H : HardRefutations) {D : Design 6}
    (hD : Linear D) (hS : Saturated D) (hc : D.card = 17) (hm : ∀ x : Label 6, 2 ≤ freq D x) :
    False
```

`MinTwoHardConditional` is built in the `MinTwoAfterQ2` environment, the same one as
`TwoGroupsJoinConditional`. In that environment case 1 (all low pairs used, C01–C17) and case 2
(q2) are kernel-checked unconditionally. Case 3 uses `not_twoGroupsCase_of_hard`. The only
hypothesis is `HardRefutations`. Build logs, source and object hashes, and axiom reports are in
`logs/build/`.

| Module | Source SHA-256 | Object SHA-256 | `-M` | Time | Peak RSS |
|---|---|---|---|---|---|
| `HardRefutations` | `bf8d6c91…02a21cd` | `5b63fced…5590a3bf` | 4000 | 3.2 s | 3.8 GB |
| `MinTwoHardConditional` | `8bf06d35…77ca5a` | `c9dcf0e2…8211d69` | 11000 | 1,170.5 s | 4.7 GB |

The import closure of `MinTwoHardConditional` has 1,086 modules
(`logs/build/closure-MinTwoHardConditional.txt`). It is resolved by
`../order17-lean-two-groups/scripts/import-path.py`, with the same NOTE on `C17Linked` as the
case-3 join: the serial route is selected.

## cake_lpr runs

cake_lpr is `github.com/tanyongkiam/cake_lpr` at commit `033aad5`. The assembly file
`cake_lpr.S` has SHA-256 `d20ceae0d8fe973a03a1ba8db623b2594161721ab9091305ae60cd581dcc78f7`,
equal to the repository's `cake_lpr.sha256`. The binary built from it has SHA-256
`c14ff49853e890436d6a2fbf66a85b9492dad1dcd2d76254f16a89f2236c8a54`. Each run used
`--CML_HEAP_SIZE=5000 --CML_STACK_SIZE=2000` (MiB). At this commit the sizes are flags; the
`CML_*` environment variables are no longer read. cake_lpr exits with 0 also when it rejects a
proof, so `tools/hard.sh` takes the verdict from the output line: `s VERIFIED UNSAT`.

| Formula | Proof source | Additions | Proof SHA-256 (as checked) | Bytes | cake_lpr | Peak RSS |
|---|---|---|---|---|---|---|
| high-double-same | `cad/high-double-same.noanchor/core.lrat` | 1,010,431 | `f2c6084b…bbe6ca` | 552,238,477 | 90.6 s | 5.1 GB |
| high-double-cross1 | `cad/high-double-cross1.noanchor/core.lrat` | 1,016,389 | `25d57959…446c2a` | 588,882,383 | 67.4 s | 5.1 GB |
| high-double-cross2 | `cad/high-double-cross2.noanchor/core.lrat` | 618,267 | `7dc0ec20…2074b` | 347,290,565 | 133.8 s | 5.1 GB |
| low-double-same.0 | `cad/low-double-same.0.noanchor/core.lrat` | 588,217 | `634c87a8…edb4` | 332,319,449 | 53.2 s | 5.1 GB |
| low-double-cross1.0 | `cad/low-double-cross1.0.noanchor/core.lrat` | 680,532 | `a696dbc1…c757b` | 395,028,178 | 103.7 s | 5.1 GB |
| low-double-cross2.0 | `cad/low-double-cross2.0.noanchor/core.lrat` | 417,398 | `8fd8007f…74201a` | 228,065,942 | 25.4 s | 5.1 GB |
| one | `claude-one/sorted.cadical.lrat` | 3,654,019 | `603fbc5c…cc30a7` | 2,550,540,241 | 712.5 s | 5.1 GB |
| zero | `claude-zero-cad/zero.lrat` (unchanged) | 3,362,785 | `a7ef4ba5…05bbc6` | 2,239,530,334 | 308.4 s | 5.1 GB |

Full hashes, including those of the input core and proof before remapping, are in
`logs/cake/<name>.log`. All proofs are pure RUP LRAT from CaDiCaL 2.1.3, `--lrat --no-binary`;
for the case-3 cores, lrat-trim and renumbering follow, as in
`../order17-lean-two-groups/scripts/cad.sh`. An earlier run on `zero`, started before this
directory existed, also reported `s VERIFIED UNSAT` (119 s, `logs/cake/zero.first-run.log`).
The proofs (0.2–2.6 GB each) are not committed. They live in `/var/tmp/claude-hard/proofs/` and
the source directories on the build machine.

### From a core proof to a proof of the Lean formula

Seven of the proofs refute a core: a subset of the formula's rows, renumbered `1..K`. For the
two high formulas `same` and `cross1`, the core comes from a drat-trim core, so some literals
are reordered. `tools/coremap.py` maps every core row to a row of the Lean rendering with the
same literal set. The map is injective, and it prefers a row with the same literal order.
`tools/remap-lrat.c` rewrites the proof: input id `i ≤ K` becomes `map[i]`, lemma id `j > K`
becomes `j − K + N` (`N` = number of rows of the Lean rendering), and literals are copied
unchanged. Neither tool is trusted: cake_lpr checks the result against the Lean rendering.

The first attempt mapped by literal set only. That map was not injective: the formulas contain
rows that are equal as sets but written in different orders. So a deletion of one core copy
removed a row that another hint still used. cake_lpr rejected it (`clause index unavailable`;
`logs/cake-failed-attempt-1/`), and the current map is injective.

## Hash identity: Lean list = checked DIMACS

`DumpHardCNF.lean` imports `TwoGroupsCNF` (the same `.olean` files as the case-3 join closure,
hashes in `logs/dump-inputs.sha256`). For each of the eight lists, an `#eval` writes
`p cnf V C`, with `V` the largest variable and `C` the list length, then one line per clause,
in list order: the literals separated by single spaces, then `0`. Runtime 16.5 s
(`logs/dump.log`). The rendered files are exactly the formulas passed to cake_lpr.

Cross-checks against the independent Python generators (`logs/dimacs.txt`):

* `oneCNF` and `zeroCNF` render byte for byte to the pinned files `one.noanchor.v2.cnf`
  (`64d28a8a…`) and `zero.cnf` (`13b12a92…`) of `../order17-lean-families`.
* The three `lowCNF δ .zero` lists render byte for byte to the generator files
  `<name>.noanchor.cnf`.
* The three `highCNF δ` lists have the same multiset of row lines as the generator files, in a
  different order (as stated in `TwoGroupsCNF.lean`).

The `#eval` runs Lean's compiled code for the same definitions that the theorems quantify over.
It is not a kernel computation. The byte-identical agreement with the separately written
generators is the cross-check on that step.

## Trusted base

* The Lean 4 kernel, for `HardRefutations.lean`, `MinTwoHardConditional.lean` and everything
  they import.
* cake_lpr: its soundness theorem in HOL4 and the verified CakeML compilation down to the x64
  assembly `cake_lpr.S`. Also trusted: the C wrapper `basis_ffi.c`, the assembler and linker,
  and the OS.
* The DIMACS rendering of `DumpHardCNF.lean`: Lean's compiler and interpreter, for 8 `#eval`s.
  This is cross-checked by the generator agreement above.
* SHA-256, to identify files across the steps.

## Reproduce

WSL, from `/var/tmp/claude-hard` (tools copied from `tools/`):

```sh
# 1. Lean rendering (16 s)
HARD_CNF_OUT=$PWD/dimacs LEAN_PATH=/var/tmp/claude-case3/objs:$(cat /var/tmp/codex-euler-lean-v436/native-lean-path) \
  /var/tmp/codex-euler-lean-v436/verified/lean-4.36.0-linux/bin/lean -j1 -M6000 DumpHardCNF.lean
sha256sum dimacs/*.cnf
# 2. remap + cake_lpr, one formula at a time (~5 GB each)
gcc -O2 -o tools/remap-lrat tools/remap-lrat.c
bash tools/serial.sh high-double-same high-double-cross1 high-double-cross2 \
  low-double-same.0 low-double-cross1.0 low-double-cross2.0 one zero   # logs/<name>.log: RESULT … VERIFIED
# 3. Lean modules on the MinTwoAfterQ2 environment
bash tools/hardjoin.sh           # build/hardjoin.log
```
