# Arbitrarily long square pairs in base 47

**Kernel-checked in Lean 4.36.0.** For every $k\ge 0$ there is a square with
$4k+2$ base-47 digits such that increasing every digit by one gives another
square of the same length. The first six-digit example in this family is

$$
23699^2=(2,21,4,28,45,27)_{47},\qquad
28213^2=(3,22,5,29,46,28)_{47}.
$$

Digits are written most significant first. This answers the question of whether
a single base in the range 4 through 200 can support unbounded lengths.
[OEIS A402459](https://oeis.org/A402459) records a five-digit observation in
that range. Taken literally for **all** solutions, the observation fails.
The sequence itself concerns **least** squares. Its value in base 47 remains
$121=11^2$, and this argument leaves the base-three conjecture open.

## Construction

Put $m=2k+1$ and $q=47^m$. We want the difference of the squares to be
the number with $2m$ digits all equal to one. Factor it as

$$
\frac{q^2-1}{46}=\frac{q-1}{23}\cdot\frac{q+1}{2}.
$$

Taking these factors as $y-x$ and $y+x$ gives

$$
x=\frac{21q+25}{92},\qquad y=\frac{25q+21}{92}.
$$

Both are integers since $47^2\equiv1\pmod{92}$ and $m$ is odd.
Also $q/5<x<y<q$, so $47^{2m-1}<x^2<y^2<47^{2m}$.
It remains to exclude the digit 46 anywhere in $x^2$.

## A two-residue test for carries

Let $D=92^2=8464$ and $M=47\cdot368=17296$. This modulus does two jobs.
First, $47D=23M$. If the digit at position $j$ from the right is 46,
then $\lfloor x^2/47^j\rfloor=47a+46$ for some $a$. Consequently

$$
47D(a+1)-D\ \le\ \left\lfloor Dx^2/47^j\right\rfloor\ <\ 47D(a+1).
$$

The residue of the middle quantity modulo $M$ would be at least
$M-D=8832$. Second, $47^3\equiv47\pmod M$, so positive powers alternate
between just 47 and 2209. In particular $q\equiv47\pmod M$.

Expand $Dx^2=441q^2+1050q+625$ and divide by $47^j$. The table gives the
integer part as a main term plus a nonnegative remainder term $t$.

| Positions | Main term | Possible residues of main term modulo $M$ | Bound on $t$ |
| --- | --- | --- | --- |
| $0\le j<m$ | $(441q+1050)47^{m-j}$ | 3055, 5217 | $\lfloor625/47^j\rfloor\le625$ |
| $m\le j<2m$ | $441\cdot47^{2m-j}$ | 3431, 5593 | $\lfloor(1050q+625)/47^j\rfloor\le1675$ |

Even the largest possible sum, $5593+1675=7268$, is below 8832.
Thus no digit is 46. Adding the repunit raises each digit by one without
carrying, as required.

## Scope and prior work

The [Lean source](LongShifts.lean) proves the length bounds and every digit
equality directly using division and remainder. The finite replay is separate.
The proof makes no assertion about which other lengths or bases work.

On 17 December 2026, searches of the [entry history](https://oeis.org/history?seq=A402459),
GitHub code and commits, DataCite, OpenAlex and the web used A402459, base 47,
digit shifts, arbitrary lengths and the example roots. Related work includes
the [two-digit classification](https://doi.org/10.5281/zenodo.24917401),
[another two-digit analysis](https://github.com/cole-dexter/research/blob/main/notes/OEIS-A402459-two-digit.md)
and [work on base three](https://github.com/ddanila/lefttosolve/tree/main/problems/a402459).
I found no earlier proof of this unbounded base-47 family in those sources.
This search cannot establish priority.
