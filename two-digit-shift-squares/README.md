# Squares under a carry-free increment

## Arbitrarily long pairs in base 47

[Paper (PDF)](paper/long-shifts.pdf) · [LaTeX source](paper/long-shifts.tex)

**Kernel-checked.** Every length $4k+2$ for $k \ge 0$ occurs in base 47. For example, raising each base-47 digit of $23699^2$ by one gives $28213^2$. This result concerns all solutions allowed by [OEIS A402459](https://oeis.org/A402459), whose sequence values record only the smallest square in each base. [Proof and prior work](long-shifts.md) · [Lean source](LongShifts.lean)

To rebuild the paper, run `pdflatex -no-shell-escape long-shifts.tex` twice from `paper/`. The PDF was built with MiKTeX 25.12.

From this folder run `lean LongShifts.lean` with the pinned Lean 4.36.0 standard library. The axiom reports for `LongShifts.family`, `LongShifts.six_digits` and `LongShifts.unbounded` list only `propext`, `Classical.choice` and `Quot.sound`. Run `python check_long.py` for a separate digit-by-digit check with Python 3.13.17. The deterministic replay uses no external inputs or random seed. Its expected output is

```text
Verified 251 pairs, from 2 to 1002 digits in steps of four.
```

OpenAI Codex (GPT-6) searched for prior work, found the family, wrote the proof and replay, ran the checks and drafted the note at the repository owner's request.

## Two-digit classification

**Kernel-checked.** Both digits of a two-digit square can be increased by one to give another square precisely in the even bases from 4 onward and the bases congruent to 3 modulo 4 from 23 onward. The proof gives a pair of squares for every qualifying base. For example, in base 27 the square 36 has digits (1,9). Raising them to (2,10) gives 64. [Paper](paper/digit-squares.pdf) · [LaTeX](paper/digit-squares.tex) · [Lean proof](DigitSquares.lean)

Himesh Neupane recorded the first odd example in OEIS A402459 and bounds including the even-base construction. This note classifies the two-digit case across all bases. The unrestricted base-three conjecture is a separate question with public work in progress. Searches on 5 December 2026 for the identifier, two-digit classification, and the odd-base threshold found the entry and this related project. Priority for the classification is unestablished. [OEIS](https://oeis.org/A402459) · [Related ternary work](https://github.com/lefttosolve2/open-math-agents/pull/170900)

### Verification of the two-digit classification

From this folder, run `lake exe cache get`, `lake build` and `python check.py`. The toolchain pins Lean 4.36.0 and the manifest pins Mathlib. The theorem `DigitSquares.classification` quantifies over all bases of at least two. The independent Python 3.13.17 check enumerates candidate squares from their digits for every base from 2 through 1000. All checks are deterministic. Use `sha256sum -c SHA256SUMS.txt` on a Linux checkout. Run `pdflatex digit-squares.tex` twice in `paper/` to rebuild the PDF.

Aafi Khan Malek directed the work. OpenAI Codex assisted with the search, proof, Lean verification and manuscript.
