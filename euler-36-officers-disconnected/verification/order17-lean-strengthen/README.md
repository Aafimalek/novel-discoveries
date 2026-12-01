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

Certificates used for the kernel replay: the default runs for case 3, `--unsat --seed=3` for
case 4 (65,125 → 63,282 additions, **1,769,833** hints) and `--unsat --seed=1` for case 5
(132,276 additions, **4,883,466** hints). Total replayed: **7,540,932** hints, against about
1.07B before.

## Lean (kernel-checked, **K**)

Lean 4.36.0 Linux (`611c117b`), `-DwarningAsError=true`, every `#print axioms` exactly
`propext, Classical.choice, Quot.sound`; receipts (source and object SHA-256) in `logs/`.

| Module | Content |
|---|---|
| `ExtraRows` | `extraDegreeRows`, `extraDegreeRows_holds` (every row holds for a linear design's numbered valuation), `withExtra F = F ++ extraDegreeRows`, `withExtra_holds`, `extraDegree_mem` |
| `StrengthenGeometry` | `zeroX_geometry_model`, `oneX_geometry_model`, `lowX_model`, `highX_model`, `twoGroupsX_geometry_model`: the geometry theorems of cases 3–5 with `withExtra` in the conclusion (same hypotheses as `zero_geometry_model`, `one_geometry_model`, `twoGroups_geometry_model`) |
| `X<Tag>Linked` (11) | `noNumberedModel : ¬ ∃ v, ∀ c ∈ withExtra F, NumberedHolds v c` for the nine two-groups formulas, `oneCNF`, `zeroCNF` |
| `StrengthenClosed` | `twoGroupsX_unsat`; **`no_design_two_groups`**, **`no_design_single_overlap`**, **`no_design_zero_overlap`**: cases 3, 4, 5 are empty, no hypothesis left (5.6 s, peak 4.8 GB) |
| `SeventeenClosed` | bridges from the case predicates of `EulerMinTwoCaseSplit` to the `PairKey` form; `not_twoGroupsCase`, `not_singleOverlapCase`, `not_zeroOverlapCase`; **`Strengthen17.card_ne_17 : ∀ D : Design 6, Linear D → Saturated D → D.card ≠ 17`**, joined with `Structure17.seventeen_cases_after_degree_one` (degree-one branch, cases 1 and 2). Built at `-M11000`: 2,703 s, peak RSS 6.9 GB, closure 1,447 modules / 12.6 GB of objects without Mathlib (`logs/join/`) |
| `MinimumEighteen` | **`Strengthen17.eighteen_le : ∀ D : Design 6, Linear D → Saturated D → 18 ≤ D.card`**, from `card_ne_17` and `LatinGap.Small.seventeen_le` (small branch, objects `olean17/` on the same flattened base). Built 2026-12-01 at `-M11000`: 484 s, peak RSS 10.2 GB, closure 2,280 modules (`logs/join/closure-MinimumEighteen.txt`, SHA-256 `1c1bf413…43cf3`); `#print axioms eighteen_le`: `propext, Classical.choice, Quot.sound`. Source SHA-256 `586afcae…c31460b99`, object `18e1409d2f66f3217c1f7712c395b4bf2e8e42c939f3e1375e070fcd58060a1f` (`logs/join/join-log.txt`) |
| `EulerOfficers` | byte-identical copy of `orthogonal-latin-square-gap/lean/EulerOfficers.lean` (SHA-256 `a030af46…6cea531`), rebuilt on the joined base: `exists_maximal_eighteen`, standard axioms, 17 s |
| `EulerMinimumAudit` | **`euler_officers_minimum : IsLeast {n : ℕ \| ∃ D : Design 6, Linear D ∧ Saturated D ∧ D.card = n} 18`**: witness and lower bound in one environment. The log prints `#print` of `Word`, `Design`, `Linear`, `Used`, `Saturated`. They match `orthogonal-latin-square-gap/lean/LatinGap.lean`, whose definition block is textually identical to `C14GeometryDeps00.lean`. Standard axioms; 216 s, peak RSS 10.8 GB, closure 2,282 modules (`logs/join/closure-EulerMinimumAudit.txt`, SHA-256 `43a5074d…aa7b`). Source `95a1814c7d273362bb2504fa0bf86144b414dead47e6a22a109228f5425c8276`, object `29fa5647032a1e7faf440de601fc3155a2f0b68ab9c1ba9955ef03dbb4986685` |

Per-formula kernel chains (`tools/runx.sh`; evidence in `logs/x/<Tag>/`: receipts, logs,
`sources.sha256`, the gzipped core, certificate hashes, `receipt-check.txt` = every module's
last receipt is exit 0 for the current source hash):

| Tag | Formula | Hints | Modules | Kernel bands | Geometry bands | CPU s | Peak GB | Objects GB |
|---|---|---|---|---|---|---|---|---|
| XHiSame | `withExtra (highCNF .same)` | 107,778 | 25 | terminal only | 16 | 343 | 2.09 | 0.11 |
| XHiCross1 | `withExtra (highCNF .cross1)` | 149,557 | 26 | 1 + terminal | 16 | 327 | 2.10 | 0.13 |
| XHiCross2 | `withExtra (highCNF .cross2)` | 171,452 | 26 | 1 + terminal | 16 | 404 | 2.12 | 0.15 |
| XLoSame0 | `withExtra (lowCNF .same .zero)` | 59,132 | 24 | terminal only | 16 | 403 | 2.08 | 0.09 |
| XLoCross10 | `withExtra (lowCNF .cross1 .zero)` | 140,422 | 26 | 1 + terminal | 16 | 416 | 2.12 | 0.14 |
| XLoCross20 | `withExtra (lowCNF .cross2 .zero)` | 100,514 | 25 | terminal only | 16 | 409 | 2.11 | 0.12 |
| XLoSame2 | `withExtra (lowCNF .same .two)` | 55,795 | 24 | terminal only | 16 | 429 | 2.07 | 0.08 |
| XLoCross12 | `withExtra (lowCNF .cross1 .two)` | 43,158 | 24 | terminal only | 16 | 451 | 2.08 | 0.07 |
| XLoCross22 | `withExtra (lowCNF .cross2 .two)` | 59,825 | 24 | terminal only | 16 | 318 | 2.05 | 0.08 |
| XOne | `withExtra oneCNF` | 1,769,833 | 94 | 14 + terminal | 64 | 2,259 | 2.56 | 0.86 |
| XZero | `withExtra zeroCNF` | 4,883,466 | 121 | 40 + terminal | 64 | 4,884 | 4.07 | 1.95 |

## Pipeline

1. `tools/strengthen.py IN OUT`: append the 18,432 rows to the hash-pinned corrected formula.
2. `tools/cadrefute.sh TAG IN`: CaDiCaL → lrat-trim → `mkcore.py` → lrat-check.
3. `tools/runx.sh CASE TAG SATCASE ORIG [XCNF]`: `../order17-lean-families/replay-family.py`
   (FastRupDriver bands, 120,000 hints each) and `stage-x.py` (recipes of every original row
   recomputed and compared with the pinned file, then every extra row; each core row gets a
   Lean membership witness in `withExtra F`; `<Tag>CoreNode%` per tag), then builds both chains,
   `<Tag>CoreMatch` (`exactRawCore`) and `<Tag>Linked`. `include_str` paths are absolute.
4. `tools/join.sh MODULE:MEM:GATE ...`: closing modules on the joined environment; the
   closure and search path come from `../order17-lean-two-groups/scripts/import-path.py`
   (`logs/join/closure-*.txt`).

   **Readahead.** The WSL disk had `read_ahead_kb = 8192`. With a closure larger than RAM
   (about 22 GB of mapped objects, 12 GB RAM), every page miss read megabytes: a first
   `MinimumEighteen` run spent 98.6% of its CPU time in the kernel (12,618 s system, 177 s
   user, 565 GB read) and was stopped after 3.7 h. With
   `echo 64 > /sys/block/sdd/queue/read_ahead_kb` (as root; not persistent) the same build
   finished in 484 s.
