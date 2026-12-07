# Dense Golomb rulers through b = 512

A ruler is a set of integer marks. Each pair measures a distance, and the same distance can appear at most **g** times. With **g + b** marks the ruler must have length at least **g + 2b − 2**. Gupta and O’Bryant’s Problem 4 asks when that shortest length first becomes possible. [Original problem](https://arxiv.org/abs/2605.14229)

**Result.** For every **4 ≤ b ≤ 512**, take the **b** cheapest entries from the multiset with **d − 1** copies of each integer **d ≥ 2**, and let **B** be their sum. The first permissible multiplicity is **B − 2b**. Reducing that multiplicity by one and removing one mark leaves the minimum length at **B − 2**. For example, 172 marks with multiplicity 140 and 171 marks with multiplicity 139 both have minimum length 202. The general threshold and one-below questions remain open beyond the range proved here. [Paper (PDF)](paper/padded-rulers.pdf) · [LaTeX](paper/padded-rulers.tex)

**Prior results.** Akwei’s v2 gives exact thresholds through 31 and one-below diameters through 12. The December 1 OEIS entry credits the threshold lower bound and records the all-size formula as a conjecture. Williams supplies the underlying AW gap schedules. We rotate schedule prefixes, shorten the two ends, and give a mark whose deletion proves the second optimum. Relative to the located tables, this adds **481 threshold values** and **500 one-below diameters**. A December 7, 2026 search of arXiv, DataCite and OEIS located no earlier solution covering these ranges. This is a statement about the public records checked. [Akwei](https://doi.org/10.5281/zenodo.24373974) · [OEIS revision](https://github.com/oeis/oeisdata/blob/cb8e17da1db254f290c44a12186e44dfb184986d/seq/A400/A400044.seq) · [Williams](https://doi.org/10.5281/zenodo.24362078)

## Verification

From this directory, run:

```sh
python construct.py
python verify.py
lean -M 1800 Ruler.lean
```

- **Certified computation.** The CSV records every hole, the cyclic cut (zero-based), and the mark to delete. The independent checker counts actual pairs for every positive distance and cross-checks by counting pairs of holes and missing end incidences. It sums the cheapest gaps afresh. Python 3.13.17 printed `VERIFIED: 509 thresholds and 509 one-below diameters, b=4..512`. Python has no package dependencies and the construction uses no random seed.
- **Kernel-checked.** Lean 4.36.0 verifies the sizes and all distance caps of the two explicit rulers at **b = 32**. The axiom audit printed `'PaddedRuler.witnesses32' depends on axioms: [propext]`.
- **Written proof.** The paper proves the matching lower bounds and evaluates Akwei’s padded greedy relaxation for all **b ≥ 4**. Combining those bounds with the certificates gives optimality on the stated interval.
- **Integrity.** Run `sha256sum -c SHA256SUMS` on a checkout with LF endings. CI regenerates and hashes the certificates, runs the independent checks, and replays Lean.

Aafi Khan Malek directed the project. OpenAI Codex assisted with the literature search, mathematics, certificate construction, verification and writing.
