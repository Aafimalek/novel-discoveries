# Correction: unjustified anchor-order rows in ten size-17 formulas

**Finding.** The shared encoder `anchored_base.py` adds four degree-order rows
`-D[1,0][d] ∨ D[1,1][d]` (`d = 3..6`), i.e. `freq(1,0) ≤ freq(1,1)`, for the two
group-1 labels of the two words through the anchor label `x`. Those rows are only
justified when the two words through `x` may still be interchanged freely. That holds in
the zero-overlap and two-neighbours normalizations, and Lean checks it there via the
geometry→CNF links in `../../order17-lean-families`. In the following normalizations, that
interchange has already been used to place the common neighbour, so the rows are **not**
implied by the written argument:

| Family | Formulas | Normalization step that uses the interchange |
|---|---|---|
| single overlap | `one` | shared neighbour placed in the first word through `x` |
| two groups, high profile | `double-same`, `double-cross1`, `double-cross2` | joint interchange of the two anchor words fixes the common group-2 neighbour |
| two groups, low profile | the six `double-*.{0,2}` | common group-2 neighbour placed in the first word of both pairs |

**Repair (computed, not Lean).** Each formula was rebuilt exactly by its pinned
generator (the archived SHA-256 reproduces in every case). Exactly the four rows were
removed (all four were present in every formula), and the corrected formula was solved
again. All ten corrected formulas are **unsatisfiable**. Each Kissat proof was verified
by DRAT-trim, and the resulting LRAT was verified independently by `lrat-check`:

| Formula (corrected) | Clauses | Kissat | DRAT-trim | lrat-check |
|---|---:|---:|---|---|
| high `double-same` | 68,706 | 134 s | VERIFIED | VERIFIED |
| high `double-cross1` | 68,706 | 167 s | VERIFIED | VERIFIED |
| high `double-cross2` | 68,706 | 178 s | VERIFIED | VERIFIED |
| low `double-same.0` | 67,368 | 145 s | VERIFIED | VERIFIED |
| low `double-cross1.0` | 67,368 | 287 s | VERIFIED | VERIFIED |
| low `double-cross2.0` | 67,368 | 178 s | VERIFIED | VERIFIED |
| low `double-same.2` | 67,356 | 11 s | VERIFIED | VERIFIED |
| low `double-cross1.2` | 67,356 | 10 s | VERIFIED | VERIFIED |
| low `double-cross2.2` | 67,356 | 6 s | VERIFIED | VERIFIED |
| single overlap `one` | 74,806 | 1,280 s | VERIFIED | VERIFIED |

The single-overlap certificate is recorded in
`../../order17-lean-families/certificates/one-noanchor/`. The other nine are recorded here:
`corrected-manifest.json` (archived and corrected SHA-256 per formula), `results.jsonl`,
`drat-proofs.sha256`, `drat-trim-summary.log`, `lrat-check-summary.log`, `tools.txt`.
Proof files are not bundled.

**Consequence.** The size-17 exclusion, and hence the minimum 18, still holds. It now
rests on the corrected formulas for these ten cases. The other 46 size-17 formulas are
unaffected by this specific issue. The all-used family, the two-neighbours case and the
zero-overlap geometry are additionally linked to the geometry in Lean, which rules out
this kind of error there.

## Replay

```sh
python -m pip install python-sat==1.8.dev24          # isolated environment
python build_corrected.py OUT                         # asserts every archived hash
for f in OUT/*.noanchor.cnf; do
  kissat -q "$f" "${f%.cnf}.drat"                     # Kissat 4.0.4, exit 20
  drat-trim "$f" "${f%.cnf}.drat" -L "${f%.cnf}.lrat" # s VERIFIED
  lrat-check "$f" "${f%.cnf}.lrat"                    # c VERIFIED
done
```
