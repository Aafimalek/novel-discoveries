# Winding areas of right-angle spirolaterals

[Paper (PDF)](paper/spirolaterals.pdf) · [LaTeX and figures](paper/spirolaterals.tex) · [Lean proof](A402918.lean) · [Independent check](check.py)

**Kernel-checked in Lean 4.36.0.** This proves both formulas proposed by Brooklyn Appling in [OEIS A402918](https://oeis.org/A402918).

Start at the origin facing east. Walk lengths 1 through k repeatedly, turning left 90 degrees after each step, until the starting position, heading and phase return together. Count each unit cell whose centre has nonzero winding number exactly once. For instance, the areas at orders 9, 10 and 11 are 209, 134 and 280.

## Result

For positive index n, take k = n + floor((n−1)/3), skipping multiples of four. Write n = 3i+r with r in {1,2,3} and put m = 2i. The support is a central rectangle and either two or four disjoint arms. Some rectangles can be empty.

| r | Order k | Area in m | Area in n |
|---|---|---|---|
| 1 | 4i+1 | 12m²+4m+1 | (16n²−24n+11)/3 |
| 2 | 4i+2 | 7m²+5m+2 | (28n²−82n+70)/9 |
| 3 | 4i+3 | 12m²+20m+8 | (16n²−56n+48)/3 |

## What Lean verifies

* `index` checks the order and its rank. `step` moves one segment. `crossing` proves the signed eastward ray test at a cell centre, exactly the winding convention in the entry. `run` takes lengths 1 through k. The heading returns after two runs for k ≡ 2 mod 4 and four runs for odd k, as used in `walk`.
* `groups` evaluates a prefix of 4i steps in every orientation. `walk1`, `walk2` and `walk3` establish closure and the winding counts. `support1`, `support2` and `support3` characterize every cell with nonzero winding, including cancellation in the third case.
* `Spirolateral.appling` proves closure and the exact area for every n ≥ 1. `Counts` requires a duplicate-free list whose members are precisely the cells in question and whose length equals the claimed integer. No bounding box or geometric assumption is supplied to the theorem.
* `Spirolateral.generating` proves the generating function coefficientwise. With zero extension to nonpositive indices, the coefficients of (1−x³)³ times the area series are 0, 1, 2, 8, 54, 34, 72, 41, 20, 16 and then all zero.

## Replay

From this directory in a clean checkout with LF line endings, Elan and Python 3.10 or newer, run

```sh
sha256sum -c SHA256SUMS.txt
lake build
lean -j 2 A402918.lean > actual.txt
python3 check.py >> actual.txt
diff -u checks.txt actual.txt
```

The proof imports only Init. The [audit](checks.txt) lists the standard axioms. The deterministic Python 3.13.17 replay uses horizontal edges and northward rays, finds closure independently and checks the first 240 areas and coefficients. It uses no network, randomness or external data. It is separate from the proof.

To rebuild the illustrated paper, run `pdflatex -no-shell-escape spirolaterals.tex` twice in `paper/` with a LaTeX distribution including TikZ. The archived PDF uses MiKTeX 25.12. Rebuilds may have different timestamps and PDF identifiers.

## Prior work and credit

Appling stated the conjectures on [OEIS](https://oeis.org/A402918) ([fixed text](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A402/A402918.seq)). The entry and [Sean A. Irvine's jOEIS implementation](https://github.com/archmageirvine/joeis/blob/61951cc95b0c986940102181a687437020de2f43/src/irvine/oeis/a402/A402918.java) give computational methods. On 17 December 2026, searches of the [revision history](https://oeis.org/history?seq=A402918), GitHub, DataCite and the web for A402918 and combinations of “spirolateral”, “area”, “winding”, “90 degrees” and “proof” located no earlier general solution. This is a search result, not a guarantee of priority or independent peer review.

At Aafi Khan Malek's direction, OpenAI Codex (GPT-6) searched for prior work, derived the rectangle argument, wrote and checked the formal proof and replay, and prepared the paper. Code and Lean are MIT licensed. The note and paper are CC BY 4.0.
