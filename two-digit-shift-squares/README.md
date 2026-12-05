# Two-digit squares under a carry-free increment

**Kernel-checked.** Both digits of a two-digit square can be increased by one to give another square precisely in the even bases from 4 onward and the bases congruent to 3 modulo 4 from 23 onward. The proof gives a pair of squares for every qualifying base. For example, in base 27 the square 36 has digits (1,9). Raising them to (2,10) gives 64. [Paper](paper/digit-squares.pdf) · [LaTeX](paper/digit-squares.tex) · [Lean proof](DigitSquares.lean)

Himesh Neupane recorded the first odd example in OEIS A402459 and bounds including the even-base construction. This note classifies the two-digit case across all bases. The unrestricted base-three conjecture is a separate question with public work in progress. Searches on 5 December 2026 for the identifier, two-digit classification, and the odd-base threshold found the entry and this related project. Priority for the classification is unestablished. [OEIS](https://oeis.org/A402459) · [Related ternary work](https://github.com/lefttosolve2/open-math-agents/pull/170900)

## Verification

From this folder, run `lake exe cache get`, `lake build` and `python check.py`. The toolchain pins Lean 4.36.0 and the manifest pins Mathlib. The theorem `DigitSquares.classification` quantifies over all bases of at least two. The independent Python 3.13.17 check enumerates candidate squares from their digits for every base from 2 through 1000. All checks are deterministic. Use `sha256sum -c SHA256SUMS.txt` on a Linux checkout. Run `pdflatex digit-squares.tex` twice in `paper/` to rebuild the PDF.

Aafi Khan Malek directed the work. OpenAI Codex assisted with the search, proof, Lean verification and manuscript.
