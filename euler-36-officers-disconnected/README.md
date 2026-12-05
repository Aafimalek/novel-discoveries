# A lower bound for maximal arrangements of Euler's 36 officers

**Cite the author preprint:** Aafi Khan Malek (2026), *The minimum size of a maximal partial arrangement of Euler's 36 officers*. Zenodo, version 2. [DOI: 10.5281/zenodo.24724081](https://doi.org/10.5281/zenodo.24724081) · [BibTeX](CITATION.bib) · [Earlier version 1](https://doi.org/10.5281/zenodo.24624423). This preprint is not a journal publication.

Euler asked whether all 36 officers can be placed in a 6×6 grid without repeating a rank or regiment in a row or column. The answer is negative. This note asks how few officers can be placed before every additional placement is blocked. [Dieter Betten's proof of the classical result](https://doi.org/10.1007/s00022-023-00669-3)

**Current result: the exact unrestricted minimum is 18.** The [complete computational proof and certificate audit](https://github.com/Aafimalek/novel-discoveries/tree/research/euler-order16/euler-36-officers-disconnected) cover the size-16 and size-17 exclusions. **Since 1 December 2026 the whole theorem is kernel-checked in Lean** (see [Complete Lean proof](#complete-lean-proof)). The files below include the earlier research note and its original size-14/15 checks.

[Paper: the minimum is 18](paper/euler-36-officers-exact.pdf) ([LaTeX](paper/euler-36-officers-exact.tex); revised 1 December 2026 with the Lean section and archived as Zenodo v2) · [Earlier research note](paper/euler-36-officers-disconnected.pdf) · [LaTeX source](paper/euler-36-officers-disconnected.tex)

## Complete Lean proof

```lean
theorem euler_officers_minimum :
    IsLeast {n : ℕ | ∃ D : Design 6, Linear D ∧ Saturated D ∧ D.card = n} 18
```

It is checked by the Lean 4.36.0 kernel with Mathlib, in one environment of 2,282 project modules, and `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. Every SAT refutation is replayed as LRAT inside the kernel, and every clause is proved valid for designs in Lean, so no solver, checker or encoder is trusted. The audit module, build logs and SHA-256 receipts are in [`verification/order17-lean-strengthen/`](verification/order17-lean-strengthen/README.md). The component-by-component history is in [`verification/MINIMUM-18-LEAN-COVERAGE.md`](verification/MINIMUM-18-LEAN-COVERAGE.md). The sizes up to 16 are in [`verification/small-sizes-lean/`](verification/small-sizes-lean/README.md). The final build reused objects compiled in separate builds, and a single-command clean rebuild script is not yet provided.

## Check the thirteen certificates

Use Python 3.10 or newer. Install the pinned CNF generator dependency and build DRAT-trim from its source. [DRAT-trim source at the checked commit](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985)

```sh
python -m pip install python-sat==1.8.dev24
python euler-36-officers-disconnected/verification/verify_certificates.py --checker /path/to/drat-trim
```

The verifier rebuilds each CNF, unpacks its trace, and requires `s VERIFIED`. The note proves why the thirteen formulas cover the cases claimed. The [Latin-square witness script](../orthogonal-latin-square-gap/verification/verify_witnesses.py) checks the 18-officer construction.

## Earlier Lean checks

The shared Lean project checks the 18-officer witness and proves the structural lower bound of 14 directly. Its two statements are `EulerOfficers.exists_maximal_eighteen` and `LatinGap.six_lower_bound`. Run `lake build` from the [Lean project](../orthogonal-latin-square-gap/lean/).

Lean's LRAT checker replayed the six certificates used to establish the 15-officer lower bound. The seven size-15 exclusions use the independent DRAT checker above. From the repository root, use the same Lean 4.36 toolchain as the shared project.

```sh
python euler-36-officers-disconnected/verification/verify_certificates.py --checker /path/to/drat-trim --lrat-dir /tmp/euler-lrat \
  --case q3-m1 --case q3-m2 --case q5-m2 --case q5-m3 \
  --case n6-f14-no_low --case n6-f14-wedge-fast
lean --run euler-36-officers-disconnected/verification/VerifyLrat.lean /tmp/euler-lrat q3-m1 q3-m2 q5-m2 q5-m3 n6-f14-no_low n6-f14-wedge-fast
```

Lean checks the unsatisfiability of the generated formulas. The reduction from partial arrangements to those formulas is proved in the paper.

OpenAI Codex assisted with the proof, computation, literature search, and note.
