# Nine separated subset sums

**Proved and checked end to end in Lean:** Nine positive real weights whose 512 labeled subset sums are pairwise separated by at least one have maximum **at least 149**. The classical upper-bound example has maximum **161**. The exact real optimum remains open.

**Current bounds: 152–161.** [Scott Schubr, *Real and integer separated subset sums at the Harper bound*, ed. 2](https://research.luminaryoddities.org/real-and-integer-separated-subset-sums-at-the-harper-bound/v/2) credits Malek with the original 149 bound and the general floor-rounding reduction, and gives the stronger lower bound 152 (Theorem 2). On December 5, 2026, we replayed the published package: 2,862 exact rejections in the first stage and 36,693 rational certificates across all 17 root cases in the second. The stronger bound is computer-certified, not verified in Lean here; this project's Lean theorem is still the 149 bound.

- [Written proof (PDF)](paper/nine-separated-subset-sums.pdf) · [LaTeX source](paper/nine-separated-subset-sums.tex)
- [Full Lean theorem, audit, and source replay](https://github.com/Aafimalek/novel-discoveries/tree/76beffd491584923083c1c3d8f2abe637dde12a3/nine-separated-subset-sums/verification/lean-real-149)
- [Exact arithmetic and example checks](verification/check.mjs): run `node nine-separated-subset-sums/verification/check.mjs` from the repository root.

The bound answers the nine-weight instance of the question in [Notik, §7, problem 4](https://arxiv.org/abs/2611.17360). The written proof cites the published integer optimum. The separate Lean proof checks the real-to-integer reduction and every integer exclusion needed for 149. Its axiom audit lists only `propext`, `Classical.choice`, and `Quot.sound`. On 2 December 2026 the whole development was rebuilt from a clean extraction of the source archive under Lean 4.36.0 and the pinned Mathlib: all 10,463 modules and the final audit passed, with the same axioms (see [`verification/lean-real-149/README.md`](verification/lean-real-149/README.md)). The paper has not been peer reviewed.

Aafi Khan Malek, independent researcher, Ahmedabad, India. Aafi selected and directed the project. ChatGPT assisted with the literature, proof development, manuscript, and verification code. Codex was not used.
