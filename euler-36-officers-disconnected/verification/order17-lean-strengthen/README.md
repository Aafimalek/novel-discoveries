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

| Formula | Before (hints) | CaDiCaL s | Core rows | Additions | Hints after |
|---|---|---|---|---|---|
| high-double-same | 69,168,831 | 0.18 | 6,855 | 4,946 | 149,557 |
| high-double-cross1 | 73,921,333 | 0.15 | 7,510 | 5,455 | 171,452 |
| high-double-cross2 | 43,996,351 | 0.16 | 6,687 | 4,573 | 107,778 |
| low-double-same.0 | 41,993,024 | 0.17 | 7,377 | 5,609 | 140,422 |
| low-double-cross1.0 | 49,754,661 | 0.13 | 7,256 | 4,902 | 100,514 |
| low-double-cross2.0 | 29,185,144 | 0.11 | 5,851 | 3,726 | 59,132 |
| one (case 4) | ≈400M | 3.74 | 21,819 | 71,381 | 2,529,673 |
| zero (case 5) | ≈365M (1,734 s) | 9.00 | 24,330 | 169,485 | 6,801,519 |
| **total** | ≈1.07B | | | | **10,059,847** |
