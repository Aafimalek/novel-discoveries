# Exact bad-science matrix optima in dimensions six, seven and eight

Suppose $d$ fair coins give independent signs and a researcher chooses $k$ unit-length linear tests before seeing them. Each test has variance one. How large can the *average largest absolute score* be? This is Stefan Steinerberger’s bad science matrix problem. [Original problem and candidate values](https://arxiv.org/pdf/2402.03205)

| Tests and coins | Exact maximum |
| --- | ---: |
| 6 tests on 6 coins | $1+\sqrt3/2$ |
| 7 tests on 7 coins | $(6+\sqrt3)/4$ |
| 8 tests on 8 coins | $2$ |

**Result.** The candidate values are global optima over all real matrices with unit Euclidean rows. More generally, for any $4\le k,d\le8$ the maximum is $((8-k)\sqrt3+2(k-4))/4$. Four coin coordinates suffice for attainment even when eight are available. The contribution is the matching upper bound. [Proof, including both verification algorithms](paper/proof.md) · [Prior-work audit](paper/prior-work.md)

**Status.** Kernel-checked in Lean 4.36.0. The theorem `BadScience.exact_optimum` proves both the upper bound and attainment for all 25 pairs of dimensions and row counts. [Lean theorem](lean/BadScience.lean) · [Audit and build instructions](lean/README.md)

The proof reduces the continuous optimization to a single inequality on the eight-cube. Two different integer algorithms derive the 48 finite maxima needed for the inequality. The large-set bound follows from orthogonality. Each finite maximum covers all subsets at its size, so the proof applies to all real test directions.

## Replay

Run from this folder with CPython 3.13.17 and its standard library.

~~~sh
python -B verification/ideals.py
python -B verification/slices.py
~~~

Both scripts print the same table and the line `PASS: eight-cube bound for m=0..128`. The first also checks the extremizing matrices on every input for all 25 rectangular cases. The second checks its recurrence against all 65,536 subsets of the four-cube. Run the following to match the full reference outputs on Linux.

~~~sh
sha256sum -c SHA256SUMS.txt
python -B verification/ideals.py | diff -u verification/ideals.txt -
python -B verification/slices.py | diff -u verification/slices.txt -
~~~

The scripts generate their integer inputs internally. They use no datasets, random seeds, optimizers or third-party packages. The theorem concerns the stated finite range.

**AI assistance.** Codex (OpenAI) derived the proof, wrote the two checkers separately, ran them, formalized the theorem in Lean, implemented the separate geometric checker and audited prior work under the repository operator’s direction. Independence here refers to the mathematical algorithms and their implementations.
