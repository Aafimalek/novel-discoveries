# Budget seventeen, configuration C2: at least one short slice

Under the [one-source setup](../README.md), a weak ground-minimal
height-at-most-six Frankl counterexample with exactly seven isolates
cannot have configuration C2 with either potentially tall slice of
height at most two. Together with the [both-tall case](seventeen-c2.md),
this excludes C2. The proof is written, with an exact finite replay.

Use the same notation and the C2 omissions listed in the both-tall
case. In particular \(T_0\) is missing, \(I=T_0\sqcup J\), and
\(R=\{t\}\cup Q\) for a point \(t\in T_0\) and a triple \(Q\subset J\).
The extra fours and triples beyond the deep pattern are the missing
four \(R\) and three of its four triples. There are twelve missing
triples and five missing fours, and all fives, sixes, and \(I\) are
present. The only deep triple is \(T_0\). A different triple is
contained in at most one of the four fours \(T_0\cup\{j\}\), and the
extra hole \(R\) alone cannot prevent a present four-extension.

Only pairs of \(T_0\) can be exceptional. For a pair in \(J\), at
least two points of \(T_0\) give unomitted mixed triples. For a mixed
pair, choose any third point of \(J\) other than its \(J\)-point, and
use the point of \(J\setminus Q\) if both of its points lie in
\(R\). This gives a present triple because it is neither a side
triple nor a triple of \(R\). As in
[the C1 short-slice proof](seventeen-c1-short.md), there are at most
two exceptional pairs. Every such pair has a present four above
it, and each repeated pair empties its four side slices.

If \(B_{T_0}\) is short, the antichain calculation in the C1
short-slice proof applies verbatim, giving \(\Psi\ge89/5+L>0\).
This includes the case where \(B_R\) is tall, since the ordinary
avoiding score of every rank-four member is nonnegative.

Suppose instead that \(B_{T_0}\) is tall and \(B_R\) is short.
The same one-sided trace restriction as for C1 leaves only
traces contained in \(T_0\) or meeting \(J\) in at least three
points. Use the C1 weights \(5,3,3/L\) on \(T_0,J,\Lambda\),
respectively, and the same score \(c(T)+3-6\mu/L\). The omission
scores are \(6\) for \(T_0\), \(12\) on each of the four fours above
it, and \(2\) on each of the eight omitted side triples. The extra
four \(R\) has omission score \(4\). Its four triples have scores
\(-6,-2,-2,-2\); any three of them sum to at most \(-6\).
The source contribution is therefore at least \(384-68=316\)
after the large omissions. Account for lower omissions with the
same slice bounds as for C1.

Only \(Q\) can be an omitted \(J\)-triple. The four \(J\) is
present and all the allowed mixed fours other than \(R\) are
present, so their slices have height at most two. The \(R\)-slice
is short by assumption. The C1 cost table therefore applies with
the two \(J\)-triple rows replaced by total cost at most
\((6L+12)+3\cdot12\). If all four \(J\)-triples are present then
their total cost is at most \(48\), within the bound. This changes
the total cost to \(107L/6+128\). The top and co-leaf maxima still
contribute \(30L+24\). Hence the weighted frequency sum is at
least
\[
 316+30L+24-(107L/6+128)=212+73L/6>0.
\]
All allowed traces of rank at least five and \(T_0\) itself
have nonnegative avoiding scores, by the same calculation as
for C1. This contradicts the weak frequency inequalities.

## Replay

From this directory run `python3 -B replay-seventeen-c2-short.py`.
The [receipt](seventeen-c2-short-replay.txt) pins the exact replay
source and output. See [the complete proof](seventeen-omissions.md) for the other configurations at this budget.
