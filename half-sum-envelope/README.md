# An affine upper bound for the McMahon–Manto recurrence

McMahon and Manto described an integer sequence whose value seemed to stay between its index and roughly 3.66 times its index. Start with 1 at index 1. To get the next term, add the next index to the current value, then halve the sum if it is even. [Original sequence (OEIS A400485)](https://oeis.org/A400485)

For every index $n\ge9$ we prove $n\le a_n\le (11n-27)/3$. The upper bound fails at index 8 and is met exactly at index 42, where the value is 145. Thus the threshold is earliest possible and the subtraction of 27 is the largest possible at this slope. A literal upper ratio of 3.66 is first exceeded at index 2,426. [Paper (PDF)](paper/half-sum.pdf) · [LaTeX](paper/half-sum.tex) · [Lean proof](HalfSum.lean)

## What happens after a restart?

Start at any index $n\ge9$ with any nonnegative integer value $x$. For any integer $t$ with $2^t>9x+77$, the same upper bound holds after every elapsed time of at least $3t$ steps, using the new index in the bound.

For every integer $h\ge0$, restart at index $n=(28+2\cdot4^h)/3$ with value $n+2$. After $4h+2$ steps the upper bound holds with equality. This proves the optimal uniform slope for this family even when both the start index and elapsed time must be arbitrarily large. Whether the original sequence starting from 1 has limiting upper ratio $11/3$ remains open here.

## The original sequence starting at 1

Its limiting upper ratio equals $11/3$ if and only if the four updates **halve, halve, retain, retain** occur in consecutive runs of every length arbitrarily far along the original sequence. Lean proves both implications. The remaining question is whether the original trajectory actually contains unbounded runs. Lean also proves that in any window starting at $n\ge9$ of length $h$ with $2^h>3n$, the ratio has an upward jump of at least $1-4/(m+1)$ at some index $m$ in that window. [Lean proof](Peaks.lean)

Exact iteration found a run of 13 blocks ending at index **93,837,874**. The value **344,072,193** there gives the closest ratio in the full range from 9 to 100,000,000, falling short by exactly $35/(3\cdot93{,}837{,}874)$. The 100-million-term check uses integer comparisons. Lean independently evaluates the smaller finite witness $a_{12414}=45509$ in its kernel. [Finite scan](verify_peaks.py)

The run length can also be tested from one term. At $n\ge40$, a run of $h\ge1$ blocks starts exactly when $n$ is even and $2\cdot4^h$ divides $33n-9a_n-77$. For the observed 13-block run this starting integer is $1{,}879{,}048{,}192=28\cdot4^{13}$ at $n=93{,}837{,}822$.

## Reproduce the proof and table

The longer scan checks every even start from 40 through **16 billion**. The first starts for 14, 15 and 16 blocks are **182,842,696**, **4,940,022,444** and **15,789,912,388**. It finds no start for 17 blocks in this range. The 14-block case reaches exact equality in the affine upper bound at index 182,842,752. Compiled Lean independently replays the seed-1 values. The kernel checks the consequences of these three inputs and proves the unconditional logarithmic recurrence of even-index double halvings. [Lean proofs](RunBounds.lean) · [Lean replay](Replay.lean) · [Independent C scan](verify_long_runs.c)

For every fixed $k$, arbitrarily large seeds congruent to 1 modulo $2^k$ eventually alternate with limiting upper ratio 3. No finite set of low bits of the seed alone forces unbounded runs. Whether seed 1 has them remains open here. [Seed-residue theorem](SeedResidues.lean)

From this directory, with the pinned Lean toolchain managed by elan, Python 3, and GNU coreutils, run

```sh
sha256sum -c SHA256SUMS.txt
lake build
python3 verify.py
python3 verify_peaks.py
cc -std=c11 -O3 verify_long_runs.c -o .lake/verify-long-runs
.lake/verify-long-runs
lake exe replay
```

Lean 4.36.0 checks the universal statements using only its standard library. The build prints the axioms for the main results. The Python checker (tested with 3.13.17) regenerates all 10,000 lines of the reference table, compares their SHA-256 to the downloaded file's digest, finds the first crossing of 3.66, and independently checks the restart construction for $0\le h\le100$. To check the reference digest directly, run `curl -fsSL https://oeis.org/A400485/b400485.txt | sha256sum` and compare with `TABLE_SHA256` in the checker. [Reference table](https://oeis.org/A400485/b400485.txt) · [Checker](verify.py)

To typeset the paper, run `pdflatex -halt-on-error half-sum.tex` twice in the `paper` directory.

## Prior work and scope

On 6 December 2026 the public search covered the sequence identifier, the recurrence in words, both authors' names, and combinations with “3.66”, “11/3”, and “limsup”. The archived OEIS entry labels the numerical observation empirical. Crossref and OpenAlex returned no records for the exact identifier. A GitHub issue and pull-request search for the identifier returned no hits before this PR. The jOEIS implementation computes the sequence terms. These searches located no earlier proof of the stated bound or public announcement of work on that proof. Unindexed publications and private work are outside their reach. [OEIS entry snapshot](https://github.com/oeis/oeisdata/blob/cb8e17da1db254f290c44a12186e44dfb184986d/seq/A400/A400485.seq) · [jOEIS implementation](https://github.com/archmageirvine/joeis/blob/2f297e8bb97885651e57e5d64ca6b97016b7bfa8/src/irvine/oeis/a400/A400485.java) · [Crossref query](https://api.crossref.org/works?query.bibliographic=A400485&rows=0) · [OpenAlex query](https://api.openalex.org/works?search=A400485)

OpenAI Codex assisted with the search, mathematical arguments, Lean formalization, verification and writing.
