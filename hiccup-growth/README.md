# Two growth laws for the hiccup sequence A403092

[Paper (4 pages)](paper/hiccup.pdf) · [LaTeX and diagram](paper/hiccup.tex) · [Lean proof](A403092.lean) · [Check output](checks.txt)

**Kernel-checked.** The formula section of [Benoît Cloitre's A403092](https://oeis.org/A403092) reports two empirical exponents. We prove both and determine the leading constants.

Start with $a(1)=3$. For $m>1$, test whether $m-5$ has appeared. If so, query $m$, otherwise query $m-2$. Add one to the previous term if the queried value has appeared and two otherwise.

Let $D(n)=a(n)-n$. Write $M(n)$ for the longest run of ones in the first $n$ differences, from $a(2)-a(1)$ through $a(n+1)-a(n)$. For every $n\ge94$, with $t=\lfloor(12n)^{1/3}\rfloor$, Lean proves

$$
t^2-52t-4\le 4D(n)\le(t+17)^2,\qquad
t-18\le M(n)\le t+15.
$$

Consequently $D(n)=(12n)^{2/3}/4+O(n^{1/3})$ and $M(n)=(12n)^{1/3}+O(1)$. The paper converts the integer inequalities to asymptotic notation.

## How the proof works

The queue stores the missing integers between the lowest possible query and the current term. At particular times its missing positions are separated by distances forming a row. The first row used is 11, 10, 4, 3 after 94 gaps. The first distance shrinks until it reaches five, when it merges with the next block. The rest of each row has an explicit recursive shape. Its length is quadratic in a parameter $r$ and the time to reach it is $r^3/12+O(r^2)$. Bounding both statistics between adjacent row starts gives the result at every index.

| Theorem in namespace `Hiccup` | What it checks |
| --- | --- |
| `recurrence` | The queue implements the earlier-membership rule. With $m=j+2$, `seen j i` tests whether $i-3$ occurs in the first $j+1$ terms. The shift handles negative queries. |
| `longest_spec` | The reported record is at least $l$ exactly when some $l$ consecutive gaps among the first $n$ are all one. |
| `seed`, `nextRow`, `merge`, `move` | The initial row, its two possible updates, and the invariant including time and record bounds. |
| `growth`, `estimates` | Bounds at arbitrary times, then the displayed integer inequalities at the same index. |

## Reproduce

Lean 4.36.0 imports only `Init`. Run from this directory with elan and Python 3 (tested with 3.13.17). The proof and replay use no external data or randomness.

```sh
sha256sum -c SHA256SUMS.txt
lake build
lean -j 2 A403092.lean > audit.log
python3 check.py >> audit.log
diff -u checks.txt audit.log
```

[CI](../.github/workflows/hiccup-growth.yml) runs these checks. Each audited theorem uses only `propext`, `Classical.choice` and `Quot.sound`. The finite seed uses kernel reduction.

**Reproducible computation.** [check.py](check.py) directly tests membership with a Python set. It checks both inequalities from 94 through one million, and checks 226 row starts including five merges. Running with assertions enabled is required. At one million it gives $D=12999$ and $M=228$. This separate test is independent of the proof.

To rebuild the paper, run the following command twice from `paper/` with pdfLaTeX (tested on MiKTeX 25.12). TikZ draws the diagram. The PDF hash identifies the distributed copy. Local rebuilds can differ in metadata and fonts.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error hiccup.tex
```

## Prior work and credit

* [OEIS A403092, revision 10](https://github.com/oeis/oeisdata/blob/33ecb2bcd4777c7ebc02738d02f5eca2896bbcd1/seq/A403/A403092.seq) and [entry history](https://oeis.org/history?seq=A403092). The formula section reports empirical growth through ten million.
* [Cloitre, Fokkink, Joshi and Rust, Example 20, p. 29](https://arxiv.org/pdf/2612.07657v2#page=29) describes shrinking and merging, states unbounded runs and announces non-morphicity with a proof to follow. Their index is one less than the OEIS step index. The contribution here concerns the two quantitative laws only.
* On 17 December 2026 we checked the entry and history, the cited example, GitHub code search for A403092, DataCite results for hiccup sequences and web searches combining the sequence number, growth, gaps and non-morphicity. We found no prior proof of these two quantitative estimates. Forthcoming or unindexed work could overlap. Priority remains open to correction.

Aafi Khan Malek directed the work. OpenAI Codex (GPT-6) conducted the search, derived the proof, wrote and ran the Lean and Python checks, and drafted the paper and documentation. Code and Lean files are MIT licensed. The paper and notes are CC BY 4.0.
