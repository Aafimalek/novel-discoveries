# Six isolates force maximum source deficit at most five

**Independently audited written proof; not a Lean theorem.** In a weak
ground-minimal height-at-most-six counterexample with exactly six
isolates and at least two forcing sources, the omitted-star pair
design has maximum source degree deficit at most five. This proof
does not assume unary stars or use the external Frankl-complete
classification, the small-ground result, or a block-design census.

## Setup and preliminary bounds

Let k count sources, N count omitted-star blocks, Q=binom(k,2),
and S=Q−N. If g_v is the number of blocks containing v, let
d_v=k−1−g_v. Choose p of minimum degree g, and write d=d_p for
the maximum deficit. The g blocks through p, with p removed,
partition the other sources into nonempty groups. Their excesses
(group size minus one) sum to d. Also g≥1 and k=g+d+1≥d+2.

For any other anchor q, the checked witness and compressed-signature
bounds give

    N+k+8+d+d_q ≤ |F(p,q)| ≤ H(g+5),
    H(m)=1+m+binom(m,2).

The lower bound follows from the actual pair witness count with
six isolates giving n≥2k+6, and the count N−g−g_q+1 of blocks
avoiding both anchors. The upper bound drops the anchor block,
retains the other g−1 p-group coordinates (within such a group
all occurrence signatures agree in this fiber), and retains
the six isolate coordinates. An extra independent identification
between two of the nominal group coordinates decreases m by one.
Each actual source link used here comes from a block through an
omitted anchor and is equality of occurrence signatures; the
argument concerns nominal classes and does not assume distinct
nominal classes have different signatures.

Use the checked incidence Cauchy inequality
N≥kg²/(k−1+g)=kg²/(2g+d). Dropping d_q, the starting pair
bounds give N≤(g²+9g+14−4d)/2. Multiplying by the positive
denominator and substituting k=g+d+1 yields

    C_d(g)=(d−16)g²−(d+28)g+4d²−14d ≤ 0.

For d=17 this is g²−45g+918, a positive quadratic with negative
discriminant. Further increasing d increases C_d(g) for g≥1
(the increment is g²−g+8d−10). Hence d≤16.

A block of size r=e+2 contributes binom(r,2)−1=e(e+3)/2
to S, which is at most 2r e/3. The incidence deficit identity
says d_v is the sum of |B|−2 over blocks through v. Hence
S≤(2/3)sum_v d_v≤2kd/3. The nominal dimension is m=g+5=k+4−d.
Expanding H(m) minus the lower bound and then applying this
loss estimate shows that the slack, even ignoring d_q, is at most

    Δ=(4−d/3)k+(d²−11d+6)/2.

One merger costs m, and two independent mergers cost 2m−1.
For a block through q but not p, every other vertex is
outside the anchor block, and the other vertices are in
distinct p-groups; otherwise two blocks share a pair.
Because q is omitted, those other vertices have identical
occurrence signatures in the p,q fiber. An off-p block of
size r thus supplies r−2 independent extra identifications.
Two distinct links between unordered p-group pairs are likewise
independent (either disjoint or forming a path on three labels).

If all nonpair blocks pass through p, their excesses sum to d,
so their total loss is at most d(d+3)/2 by convexity of e².
With this sharper loss bound the nominal slack is at most

    (d−4)(d−k)+3−d_q.

Choose q in a nontrivial p-group, which exists for d≥6, and
then d_q≥1. Since k≥d+2, this slack is negative for d≥6.
We therefore assume an off-p nonpair block exists whenever
we are trying to exclude d≥6, and choose q in such a block
to require at least one merger.

## Deficits nine through sixteen

The one-merge condition demands Δ≥m. Its difference is

    Δ−m=(3−d/3)k+(d²−9d−2)/2.

For d=9 it is −1 and is impossible. For 10≤d≤16 the equation
gives the upper k in the table below. On g≥1 the relevant
C_d(g) is strictly decreasing (its quadratic coefficient
is nonpositive and its linear coefficient negative), so its
minimum allowed value occurs at g=k_max−1−d.

| d | Largest possible k | Largest g | Minimum C_d(g) |
|---:|---:|---:|---:|
| 10 | 12 | 1 | 216 |
| 11 | 15 | 3 | 168 |
| 12 | 17 | 4 | 184 |
| 13 | 18 | 4 | 282 |
| 14 | 20 | 5 | 328 |
| 15 | 22 | 6 | 396 |
| 16 | 23 | 6 | 536 |

Every value is positive, contradicting the Cauchy inequality.

## Deficits six, seven and eight

For d=6,7,8 the difference
Δ−(2m−1)=(2−d/3)k+(d²−7d−8)/2 is negative (the respective
constant terms are −7, −4, 0 and the last slope is negative).
So two independent mergers are impossible. Every off-p
nonpair block is a triple, and at least one exists.

Each off-p triple uses three different p-group labels.
For a given participating vertex q, all off-p triples
through q have the same unordered pair of *other* labels:
otherwise in the p,q fiber two distinct exterior links
would give two mergers. Therefore the triples can be
partitioned into label classes, with disjoint participating
vertex sets even if some p-group labels occur in multiple
classes.

Within one class let 1≤a≤b≤c count the participating
vertices in the three groups, and e=a+b+c−3. There are at
most ab triples, because no pair from the first two groups can
be used twice. Hence three times the triple count minus the
participating vertex count is at most 3ab−a−b−c.
If a p-group of size s is used by r≥1 classes, their
disjoint used vertices total at most s, so its contribution
to total class budget is at most s−r≤s−1. Unused groups
contribute zero. Thus sum of all class budgets e is at most d.

The maxima at each exact budget, obtained by listing positive
ordered triples of sum e+3, are:

| e | Maximizing triple (a,b,c) | Maximum |
|---:|:---|---:|
| 0 | (1,1,1) | 0 |
| 1 | (1,1,2) | −1 |
| 2 | (1,2,2) | 1 |
| 3 | (2,2,2) | 6 |
| 4 | (2,2,3) | 5 |
| 5 | (2,3,3) | 10 |
| 6 | (3,3,3) | 18 |
| 7 | (3,3,4) | 17 |
| 8 | (3,4,4) | 25 |

The best sum under total budgets 6, 7, 8 is 18, 18, 25
respectively. For budgets six or seven, avoiding an e=6 or
e=7 entry gives at most max(10+1,6+6)=12. At budget eight,
the best alternatives to e=8 are at most
max(18+1,17,10+6,6+6+1,5+5)=19.
Zero-budget entries and negative entries cannot improve
these bounds. With at most k−1 participating vertices,
the number t of off-p triples satisfies

    3t ≤ k+17 for d=6,7;       3t ≤ k+24 for d=8.

At an anchor q in an off-p triple the cap drops to
H(k+3−d), and d_q≥1. Thus

    S ≥ (d−3)k + (−d²+9d+4)/2.

On the other hand S≤d(d+3)/2+2t. The preceding bounds
on t force a contradiction for d=6 at k≥12, d=7 at k≥12,
and d=8 at k≥15 (check the first k in each range; the lower
bound then grows faster). The one-merge condition Δ≥m
already requires k≥10,12,15 for d=6,7,8 respectively.

Only d=6 with k=10 or 11 remains, and t≤9. If the total
excess six is split into at least two positive p-groups,
the squared excess sum is at most 5²+1²=26, so the
p-block loss is at most (26+18)/2=22. This gives S≤40
against the required 41 or 44. If all excess six lies
in one group, it has size seven and the other two or
three groups are singletons. Every off-p triple uses
at least two of those singleton vertices. No pair of
singletons can be used twice, so t≤1 for k=10 and t≤3
for k=11. Then S≤27+2t is again too small. All d≥6
are excluded, giving the claimed d≤5 and maximum block
size at most seven.

## An additional restriction in the remaining range

For d=3,4,5 the difference
Δ−(3m−3)=(1−d/3)k+(d²−5d−12)/2 is strictly negative.
Hence at a minimum-degree anchor p there can be at most
two additional independent exterior mergers in any p,q
fiber, and every off-p block has size at most four.
If an off-p quad exists, its two mergers make
Δ−(2m−1)≥0 necessary, requiring k≥10,15,27 at d=3,4,5
respectively. These restrictions do not exclude those
remaining deficits.

Prior structural inputs are the checked omitted-star
pair design, pair-fiber witness count, compressed link
signature equality and Sauer cap, and the intermediate
Cauchy bound in the degree proof of
`FranklAtLeastThreeIsolates`. The audit did not execute
Lean, an FC check, or a design census.
