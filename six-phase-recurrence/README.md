# Six affine subsequences of OEIS A400113

Manto and McMahon observed that the ratio of term to index in their sequence seemed to stay between 1/6 and 7/3 from index 10 onward. We prove these bounds from index 7 and determine the exact limiting lower and upper ratios, **1/3 and 7/3**. [Original sequence entry](https://oeis.org/A400113) · [Archived observation and original terms](https://github.com/oeis/oeisdata/blob/cb8e17da1db254f290c44a12186e44dfb184986d/seq/A400/A400113.seq)

Starting at index $6k+6$, for every $k\ge0$ the next six values including that index are
$2k,\ 2k+3,\ 8k+11,\ 14k+20,\ 4k+5,\ 10k+16$.
The lower line $3b_n=n-6$ and upper line $3b_n=7n-3$ each hold with equality on an infinite subsequence. [Paper](paper/six-phase.pdf) · [LaTeX](paper/six-phase.tex) · [Lean proof](SixPhase.lean)

**Which indices can be the first meeting with a larger seed?** For every $N\ge12$, some seed larger than 1 first joins the original sequence at $N$ exactly when $N$ leaves a remainder other than 4 upon division by 6. The proof constructs the seed by lifting a different predecessor backwards to index 1. Whether every larger seed eventually joins remains open here. [Lean first-meeting proof](FirstMeeting.lean)

## Verification

Every positive seed through $2^{1000}$ agrees with seed 1 by index **115,224**, where the common value is **38,406**. Three-step contraction puts all these seeds among just 18,008 possible states at index 3,001. The certificate checks the transitions from that interval into a singleton using Lean's kernel. Universal merging is equivalent to successful interval checks at arbitrarily large starting block counts. [Contraction and equivalence](Capture.lean) · [Concrete Lean certificate](certificates/MergerCertificate.lean)

Every residue class modulo every power of two contains arbitrarily large seeds joining any prescribed orbit. This includes seed 1. A counterexample to universal merging would likewise have seeds joining it in every such class. [Lean proof](ResidueBasins.lean)

Run the following commands from this directory. Lean 4.36.0 uses the standard library and prints the axioms of the main results. Python 3 compares the formulas with direct iteration at every index from 6 to one million, checks all 70 prefix terms in the archived OEIS entry, and reconstructs and replays first meetings through index 150.

```sh
lake build
python3 verify.py
python3 certify_merger.py
```

The LaTeX paper builds with two runs of `pdflatex -halt-on-error six-phase.tex` in the paper directory. Public searches on 6 December 2026 for the sequence identifier, its authors and six-phase or closed-form proofs located the empirical observation. I found no earlier proof of these formulas or the first-meeting classification in those searches. Priority over unindexed or private work is unknown. OpenAI Codex assisted with the search, proofs, formalization and writing.
