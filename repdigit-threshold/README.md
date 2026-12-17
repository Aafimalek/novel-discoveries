# The first integer requiring n decimal repdigits

**Kernel-checked.** Gilbert Komin's conjecture for [OEIS A336748](https://oeis.org/A336748) holds for every $n\ge5$.

A repdigit is a positive integer like 7, 44 or 999 whose decimal digits are
all equal. Repetitions are allowed. The smallest integer whose shortest
sum uses exactly $n$ repdigits is

$$
a(n)=\frac{10^{n-1}-3n-3328}{3}.
$$

For example, $a(5)=2219=1111+999+99+9+1$. Every smaller nonnegative
integer needs at most four terms, and 2219 cannot be made with four.

[Paper (PDF)](paper/repdigit-threshold.pdf) · [LaTeX source](paper/repdigit-threshold.tex) · [Lean proof](A336748.lean) · [Independent finite replay](check.py) · [Check output](checks.txt)

## What was known

Falcon Shapiro submitted the sequence in 2020. Gilbert Komin [proposed the
formula on 14 December 2026](https://oeis.org/history?seq=A336748).
[Noah Puckett's partial proof](https://github.com/NoahPuckett-IO/Puckett_Math/blob/d20c4346e4ef78d5db5a8bab1f9e0ab94059a04c/OEIS/A336748-RepdigitSums/THEOREM_A336748_partial.md)
established the obstruction for $n\ge6$ and cited the computed value at five.
His note identifies the missing step as covering every smaller integer.
Here a constructive argument supplies that step. The Lean proof also adapts
the obstruction to include five directly.

On 17 December 2026, searches of the OEIS entry and history, GitHub code,
commits, issues and repositories, the web, OpenAlex and DataCite found no
prior complete solution. Queries included A336748, Komin, Shapiro,
repdigit sums, 3328 and the terminal value 333333332211. The search cannot
establish priority.

## Proof

Write $R_j=(10^j-1)/9$, so $R_0=0$ and $R_{j+1}=10R_j+1$.
Set $l=n-1\ge4$ and $B=3R_l-l-1110$, the proposed value.
A coefficient $d$ at length $j$ costs at most $b$ summands whenever
$0\le d\le9b$, by splitting $d$ into digits.

### Covering all integers below B

Let $0\le N<B$. Greedily divide by $R_l,R_{l-1},\ldots,R_1$.
Each coefficient is at most nine except that a ten can occur with zero
remainder. A ten costs two terms. If any column is zero, or if there is
no ten, the budget of $l$ terms suffices.

The only difficult case therefore ends in a ten at length one, with every
higher coefficient positive. Replace $10R_1$ by $R_2-1$ and keep
normalizing through adjacent nines. This gives

$$
N+s=\sum_{i=s+1}^l d_iR_i,\qquad 1\le d_i\le9.
$$

Overflow past the top would give $N+l=R_{l+1}$, which is too large.
Thus $1\le s<l$, and the leading coefficient $b=d_l$ is one or two
because $N+s<3R_l$. We have $s$ unused slots but must subtract $s$.

**Splitting the leading term.** Replace $bR_l$ by $10bR_{l-1}$,
reducing the value by $b$. Continue downwards, at each step splitting
the next prescribed number of repunits. Choose the following amounts
in order, with total $s$.

- For $b=1$, use $s$ ones.
- For $b=2$ and even $s$, use $s/2$ twos.
- For $b=2$ and odd $s\ge5$, use $(s-3)/2$ twos and a final three.

To check the cost, suppose $u$ units were split in the preceding column
and $v$ are now split here. The coefficient changes from $d$ to
$d+10u-v$. At intermediate steps $u\le v\le3$, so the increase costs
at most $u$ extra slots. At the last step $v=0$, and $u+1$ extra slots
suffice. The leading slot has been freed, so the net increase is at most
$s$. The chain has at most $s\le l-1$ steps.

**The two exceptions.** Suppose $b=2$ and $s$ is one or three. Some
coefficient below the top must be less than nine. Otherwise, summing
$9R_i=R_{i+1}-R_i-1$ would give
$N=3R_l-R_{s+1}-(l-1)\ge B$, since $R_{s+1}\le1111$.

Choose such a position $i$ with $s<i<l$.

- If $s=1$, add ten to $d_i$ and subtract one from $d_{i+1}$.
  This lowers the value by one and costs at most one extra term.
- If $s=3$ and $i\le l-3$, change four successive coefficients starting
  at $i$ by $(10,9,9,-1)$. This lowers the value by three and costs
  at most three extra terms.
- Otherwise $s=3$ and one of the two coefficients just below the top
  is below nine and positive. Delete $2R_l$ and increase the coefficients
  at $l-2,l-1$ by 10 and 19 respectively. The value drops by three.
  The two new columns cost at most six terms together. When $l=5$,
  the lower of these columns was zero and the other is at most eight,
  so five terms suffice. At $l=4$ there is no possible position $i$.

This proves coverage. In particular we can represent $B-1$ and append
a single 1, so $B$ itself has a representation with at most $l+1$ terms.

### Why B needs more than l terms

Suppose $B$ has a representation padded to $l$ terms using zero
coefficients if necessary. Let $C$ be the sum of the individual digits,
and let $X$ be the sum of $d\,10^{j-1}$ over terms $dR_j$.
Then $10X=9B+C$ and $C\le9l$. Substituting for $B$ gives

$$
X+t=1000(3\cdot10^{l-4}-1),\qquad C+10t=9l-7
$$

for an integer $t\ge0$. Indeed $9l-C$ is nonnegative and congruent
to seven modulo ten, so it equals $7+10t$.

The target word on the right begins with 2, has $l-4$ nines, and ends
in three zeros. Its digit sum is $A=9(l-4)+2$, so $C+10t=A+27$.
At any stage, when removing a last digit $m$, let $Z$ be the digit
total of the remaining terms and $v$ the carry into the next column.
Then $C+t=Z+m+10v$. The remaining target has digit sum $A-m\le Z+v$
because decimal carrying cannot increase the digit sum.

If $t>0$ initially, each of the three final zeros forces a positive
outgoing carry. Each carry costs at least nine in digit sum, giving
$C+t\ge A+27$, impossible. Thus $t=0$ and the unused capacity
$9l-C$ is seven.

For the rest of the argument, use $C,A,t$ for the current totals and
incoming carry. Maintain $C+10t=A+27$ and unused capacity at most seven.
At a last digit $m\in\{0,9\}$, the preceding column equation gives
$t+v\le3$. Since $A\equiv2\pmod9$, the possible positive $t$ all fail.

- At $t=1$, unused capacity is eight modulo nine.
- At $t=2$, unused capacity is zero. Yet $Z=A-m+9-10v$ is one or two
  modulo nine, since $v\le1$. The remaining terms would need slack.
- At $t=3$, unused capacity is one and $v=0$. Then $Z=A-m$ is two
  modulo nine, requiring at least seven units of slack.

Therefore $t=0$ at this step, so $Z+10v=(A-m)+27$ and the invariant
passes to the remaining word. At the leading 2 we would have
$X+t=2$ and $C+10t=29$ with $C\le X$, impossible. This proves the
obstruction and finishes the formula.

## Verification

The [single Lean file](A336748.lean) imports only Lean's Init library.
From this directory with Lean 4.36.0 and Python 3.13.17, run

```sh
sha256sum -c SHA256SUMS.txt
lean A336748.lean
python3 check.py
```

To rebuild the paper, run `pdflatex -no-shell-escape repdigit-threshold.tex` twice from `paper/`. The PDF was built with MiKTeX 25.12.

The optional Lake build is `lake build`. The theorem `Repdigits.komin`
uses lists of positive decimal repdigits and proves attainment, minimal
length and coverage of every smaller nonnegative integer. The internal
capacity predicate allows zero padding, which is removed in the list
translation. All three axiom reports list only `propext`,
`Classical.choice` and `Quot.sound`.

The independent Python replay computes all reachable amounts through
3,400,000 by shifting a bitset for each possible repdigit. It checks
the first eight thresholds. Both checks are deterministic, with no
external data or random seed. [checks.txt](checks.txt) records their
combined output with LF line endings.

OpenAI Codex (GPT-6), directed by the repository owner, searched prior
work, developed the coverage argument, adapted the obstruction, wrote
the Lean proof and Python replay, ran the checks and drafted this note.
