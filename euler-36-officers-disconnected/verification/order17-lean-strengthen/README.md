# Size 17, hard formulas of cases 3, 4, 5: strengthened by all-group degree rows

Goal: make the eight hard size-17 formulas (six of case 3 "two groups", case 4 single
overlap, case 5 zero overlap) small enough for kernel LRAT replay.

Method: append `extraDegreeRows` (from `../order17-lean-degree-one/DegOneCNF.lean`) to each
corrected formula: for every ordered group pair `(g,h)` with `h ≠ g` and `h` not the archived
degree partner of `g`, every label `a`, adjacency pattern `t` of `(g,a)` towards `h` and
`d = 1..6`, the row says `pattern t → (freq (g,a) ≥ d ↔ d ≤ popcount t)`. It is valid in every
linear design (`extraRow_holds`, `card_neighbors`) and uses only the pair and threshold
variables, whose numbering is shared with the archived encoders (checked: the base degree rows
of these formulas use partners `0↔1, 2→0, 3→0`, as `EXTRA` assumes). 18,432 rows per formula.

## SAT results (computed, **D**: lrat-check `c VERIFIED` on the renumbered core and proof)

CaDiCaL 2.1.3 `-q --lrat --no-binary`, lrat-trim `--ascii --rup`, `tools/mkcore.py`, lrat-check
(`tools/cadrefute.sh`). Logs: `logs/sat/`.

| Formula | Before (hints) | CaDiCaL options | Core rows | Additions | Hints after |
|---|---|---|---|---|---|
| high-double-same | 69,168,831 | default | 6,687 | 4,573 | 107,778 |
| high-double-cross1 | 73,921,333 | default | 6,855 | 4,946 | 149,557 |
| high-double-cross2 | 43,996,351 | default | 7,510 | 5,455 | 171,452 |
| low-double-same.0 | 41,993,024 | default | 5,851 | 3,726 | 59,132 |
| low-double-cross1.0 | 49,754,661 | default | 7,377 | 5,609 | 140,422 |
| low-double-cross2.0 | 29,185,144 | default | 7,256 | 4,902 | 100,514 |
| low-double-same.2 | 3,314,584 | default | 4,845 | 3,836 | 55,795 |
| low-double-cross1.2 | 1,798,483 | default | 4,822 | 3,733 | 43,158 |
| low-double-cross2.2 | 1,593,195 | default | 5,160 | 3,907 | 59,825 |
| one (case 4) | ≈400M | `--unsat` | 22,247 | 65,125 | 1,816,157 |
| zero (case 5) | ≈365M (1,734 s) | `--unsat` | 24,448 | 139,798 | 5,131,243 |

Each case-3 formula takes 0.1–0.2 s, case 4 about 4 s, case 5 about 9 s. Seeds and options
vary the hint count by about ±20% (logs/sat: default, `--seed=1..6`, `--unsat`, `--plain`).
The `.2` formulas were already kernel-refuted unstrengthened; they are redone strengthened
so that the final environment does not import the larger old replays.

## Lean (kernel-checked, **K**)

| Module | Content |
|---|---|
| `ExtraRows` | `extraDegreeRows`, `extraDegreeRows_holds` (every row holds for a linear design's numbered valuation), `withExtra F = F ++ extraDegreeRows`, `withExtra_holds`, `extraDegree_mem` |
| `StrengthenGeometry` | `zeroX_geometry_model`, `oneX_geometry_model`, `lowX_model`, `highX_model`, `twoGroupsX_geometry_model`: the geometry theorems of cases 3–5 with `withExtra` in the conclusion |
