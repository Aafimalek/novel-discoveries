# Odd composite partners at powers of two

**Kernel-checked.** Every odd composite integer has a larger odd composite partner whose sum with it is a power of two. This answers the occurrence question in the comments to Ali Sada's A401106. For example, 9 + 119 = 128, and 119 = 7 × 17. The entry also counts representations with scaled summands. [Original question](https://oeis.org/A401106) · [Paper PDF](paper/partners.pdf) · [LaTeX](paper/partners.tex)

## Results

- **General theorem.** Start with a power of two exceeding each chosen odd integer by at least two. Each seed difference is odd. Euler's theorem gives a positive period that preserves its divisibility at later exponents. A common multiple of the periods supplies infinitely many simultaneous partners for any finite set of positive odd integers. The Lean theorem `simultaneous` quantifies over every odd shift in a bounded interval, with the same explicit exponents throughout. The theorem `sada` spells out the original occurrence claim. [Lean source](Partners.lean)
- **Exact finite minimum.** The first power that works for all 14 odd composites up to 64 is 2³¹. The cutoff 64 is an illustrative finite question introduced here. Lean checks composite complements at 31 and an obstruction at every smaller exponent. The Python script independently searches by exact trial division. [Lean certificates](SmallestPower.lean) · [Independent check](verify64.py)

## Exact minima beyond 64

Let E(B) be the smallest exponent for which every odd composite at most B has a distinct odd composite complement at the same power of two. The minimum is constant on each inclusive range below. [Lean certificates](Profile.lean)

| Cutoff B | E(B) |
| --- | ---: |
| 64–68 | 31 |
| 69–76 | 34 |
| 77–90 | 39 |
| 91–116 | 44 |
| 117–128 | 51 |
| 129–142 | 52 |
| 143–230 | 71 |
| 231–248 | 79 |
| 249–294 | 85 |

At 295 the exponent must exceed 85 because 295 is composite and its complement at exponent 85 is prime. The computation stopped after certifying this boundary. On each interval Lean checks attainment at the largest cutoff and an obstruction at the smallest cutoff for each newly excluded exponent.

For **every B ≥ 9**, put H = ⌊(B−3)/2⌋ and let L be the least common multiple of 1 through H. Then **B+4 ≤ 2^E(B)** and **E(B) ≤ 1+2L**. The lower bound follows from an odd multiple of three within five of B. The upper bound uses c−2 as a proper divisor of the partner of each eligible c. It is a sufficient bound that can greatly exceed the observed minimum. [General Lean proof](Bounds.lean)

## Replay

From this directory with Elan and Python 3 installed, run the following commands. The toolchain file selects Lean 4.36.0. The Lake manifest pins Mathlib and its dependencies.

```sh
lake exe cache get
lake build
python verify64.py
```

The build prints axiom dependencies for the general results, the least exponent at 64, the nine intervals, and the strict lower bound at 295. Each list contains only `propext`, `Classical.choice`, and/or `Quot.sound`. The separate standard-library Python replay at 64 ends with `Verified: 14 odd composites, least common exponent 31.` It was tested with Python 3.13.17.

To regenerate the longer certificate, install SymPy 1.14.0 in a Python environment and run `python generate_profile.py replay.lean`, then compare the bytes against `Profile.lean`. SymPy proposes witnesses. Lean checks their arithmetic and primality independently. On Linux, run `sha256sum -c SHA256SUMS.txt` for the archived file digests. To typeset the note, run `pdflatex partners.tex` twice from `paper/`.

## Public prior-work check

Checked 5 December 2026. OEIS revision 18 still posed the question. GitHub issue and pull-request searches for `A401106` returned no matches before this PR. GitHub code search located Sean A. Irvine's jOEIS implementation, which counts representations for individual exponents. Crossref and OpenAlex returned zero records for the identifier. Web searches also used the verbal question, shifted-exponential forms, and the finite minimum. No reviewed result supplied an earlier answer to Sada's exact question, a public project pursuing it, or the minimum reported here. Public searches cannot establish exclusive priority or reveal private work. [OEIS snapshot](https://github.com/oeis/oeisdata/blob/cb8e17da1db254f290c44a12186e44dfb184986d/seq/A401/A401106.seq) · [jOEIS implementation](https://github.com/archmageirvine/joeis/blob/04b0668d17b271cfae5dce1113b3a928867aa615/src/irvine/oeis/a401/A401106.java) · [Crossref query](https://api.crossref.org/works?query.bibliographic=A401106&rows=0) · [OpenAlex query](https://api.openalex.org/works?search=A401106&per-page=1)

The underlying modular observation is classical. Järviniemi and Teräväinen explicitly describe the arithmetic progressions on which a prime divides a shifted exponential in section 1.2. Their density questions are substantially stronger. This note contributes the application to Sada's question, a simultaneous construction, and a formal proof with an exact finite example. [Related paper](https://arxiv.org/abs/2010.01789)

## Credit

Aafi Khan Malek directed this work. OpenAI Codex assisted with problem selection, the prior-work search, mathematical argument, Lean proofs, independent computation and writing. Ali Sada posed the occurrence question.
