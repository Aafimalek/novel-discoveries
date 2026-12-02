# Searching for a six-chromatic unit-distance graph (exact, calibrated)

**Status: no six-chromatic graph found.** Everything below is a calibrated,
exact computation. The unrestricted bounds remain 6 ≤ χ(ℝ²) ≤ 7 (the lower
bound by the analytic argument of OpenAI's September 2026 preprint, which
states that its finite non-5-colourable graph is only *existential*). No
explicit finite 6-chromatic unit-distance graph is known; finding one would be
new. Nothing here claims one.

## 1. Calibration: Heule's 510-vertex 5-chromatic graph

Source: `marijnheule/CNP-SAT` at `bb414955a6ef5f49f7df2b245b1e778aa67c068a`
(`vtx/510.vtx` sha256 `66defa17…5b37`, `edge/510.edge` sha256 `c6178b5a…ac0a`).
Upstream data is not redistributed; clone it to `/var/tmp/claude-tools/cnp-sat`.

* `qfield.py` – exact arithmetic in Q(√2,√3,√5,√7,√11,√13) (canonical
  coefficient dicts; equality is field equality) and a parser for the
  Mathematica coordinates (`Sqrt[11/3]`, divisions by field elements, …).
* `exact_graph.py` – parses all 510 points exactly (they lie in
  Q(√3,√5,√11)), checks they are distinct, recomputes **all** unit pairs
  (float window 10⁻², each candidate decided exactly), and compares with the
  upstream edge list: 2,504 edges, listed = complete, 0 near misses.
* 4-colouring CNF (2,040 vars, 10,529 clauses; triangle 0,3,4 fixed to colours
  0,1,2, sound by colour symmetry), sha256 `402a62b9…23e9`.
* Kissat 4.0.4: UNSAT in 16 s (61,764 conflicts). `drat-trim`: VERIFIED,
  41,633 core lemmas, 2,302,997 resolution steps, 0 RAT. `lrat-check`:
  VERIFIED. Log: `calibration-510/calibration.log`; DRAT:
  `calibration-510/g510-4.drat.xz`.
* `directions.py`: the 72 signed edge directions are (up to 6 exceptional ones)
  products ω₁₂ᵃ·σ₃ᵇ·σ₄ᶜ with ω₁₂ = e^{iπ/6}, σ₃ = (√33+i√3)/6 (half of the
  Moser angle arccos 5/6), σ₄ = (√15+i)/4 (half of arccos 7/8); the origin has
  eccentricity 4.

The [solver-free all-pairs calibration](../g510-lean/README.md) verifies the same 2,504 unit pairs and pinned CNF with integer coefficients. That directory also contains the Lean development. Its strict builds have passed, as summarised in its [status section](../g510-lean/README.md#status-on-2-december-2026).

## 2. Six-chromatic search (five-colour tests)

Tools: `ring.py` (fast exact integer encoding over Q(i,√3,√5,√11), exact
integer unit test), `graphs.py` (named exact point sets), `tabucol.c`
(TabuCol local search), `forced_pairs.py` / `run_forced.py`,
`local_colour.py`, and the solver-independent `check_colouring.py`, which
re-parses every coordinate with exact Fractions and recomputes all unit pairs
with separate code before checking a colouring.

**Forcing-pair method.** A non-adjacent pair (u,v) at distance d that is equal
in every 5-colouring of G gives a 6-chromatic graph at once (rotate a copy of G
about u by the angle moving v a unit distance). A pair forced *different* is a
d-edge gadget. Candidates are filtered by many diverse colourings and each
survivor is decided by one solver call (edge uv added, or u,v identified);
UNSAT answers would be kept as CNFs for independent proof checking.
Sanity check (`fp_demo.py`): the 3-colour diamond tips are found forced equal.

RESULTS_TABLE

## Why cheap certificates cannot work

Croft's measurable unit-distance-avoiding set has density ≈0.229 > 1/5, so
averaging its translates shows every finite unit-distance graph has
independence ratio at least 0.229 and fractional chromatic number at most 4.37. A finite
6-chromatic witness therefore cannot be certified by Hoffman/Lovász-type
spectral or weighting bounds; it needs a genuinely combinatorial (SAT-type or
de Grey-type rigidity) argument.
