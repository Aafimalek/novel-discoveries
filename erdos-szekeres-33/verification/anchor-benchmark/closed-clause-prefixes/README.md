# Closed formulas for ES33 clause addresses

This extends the [checked numeric-address generator](../numeric-clause-address/README.md) with closed binomial formulas for the start of each tuple block. The existing local slot formulas then give raw body positions. The claim is about ordering and counts. It does not verify the external DIMACS file in Lean or prove UNSAT.

Set C(N,r)=0 when N<r, including negative N. For l≥0 and j≥0 define a clipped convolution

    F(N,l,j) = sum_{d=1..N} min(l,d) C(N-d,j)
             = C(N+1,j+2) − C(N-l+1,j+2).

Write min(l,d) as the count of t≤l with t≤d, exchange the sums, and apply the hockey-stick identity twice. For a prefix of first coordinates a'<a, put R(n,a,l,j)=Σ_{a'<a} F(n−1−a',l,j). Its formula is

    C(n+1,j+3) − C(n−a+1,j+3) − C(n−l+1,j+3) + C(n−a−l+1,j+3).

For the weighted prefix Σ a'F(n−1−a',l,j), use Rw=G(n,j+2)−G(n−l,j+2), where

    G(m,r)=(m−r)[C(m+1,r+1)−C(m−a+1,r+1)]
           −(r+1)[C(m+1,r+2)−C(m−a+1,r+2)].

This follows from (m−u)C(u,r)=(m−r)C(u,r)−(r+1)C(u,r+1) with u=m−a'. If m−r<0 the accompanying binomial difference is zero, so a Lean Nat version can use truncated subtraction for that coefficient.

## Pair family

Let l=L−1 and gap d=c−a. Row weight is min(l,d)+[d≥l]. Sum all first coordinates below a using R(n,a,l,0) plus C(n−l+1,2)−C(n−a−l+1,2). On first coordinate a sum gaps through m=c−a−1 using F(m,l,0)+max(0,m−l+1). Add these parts for the block start.

## Triple families

Let S=L−2, T=max(0,L−3), N=n−1−a, d=b−a and e=c−b−1. Cap weight is min(S,d)+(n−1−c)min(T,d). Cup weight is min(S,c−b)+a min(T,c−b). For cap, summing all last coordinates gives (N−d)min(S,d)+C(N−d,2)min(T,d). For cup, the fixed first coordinate has aggregate F(N,S,1)+aF(N,T,1), since each fixed gap c−b occurs for N−(c−b) choices of b.

For cap, earlier first coordinates contribute R(n,a,S,1)+R(n,a,T,2). Earlier middle coordinates use truncated F, summing only gaps below d. Subtract its tail from F(N,l,j). Put N'=N−d+1 and write the tail with gap d−1+u as

    min(l,d−1) C(N',j+1) + F(N',max(0,l−d+1),j).

Use l=S,j=1 and l=T,j=2. Earlier last coordinates contribute e·min(S,d)+(e(n−b−2)−C(e,2))min(T,d).

For cup, earlier first coordinates contribute R(n,a,S,1)+Rw(n,a,T,1). Earlier middle coordinates contribute H(S)+aH(T), where H(l) is the hockey-stick sum of F(N−d',l,0) over 1≤d'<d. Its four terms are C(N+1,3)−C(N−d+2,3)−C(N−l+1,3)+C(N−d−l+2,3). Earlier last coordinates contribute F(e,S,0)+aF(e,T,0).

For either side the total pair, support, transition counts are respectively R(n,n,L−1,0)+C(n−L+2,2), R(n,n,S,1), R(n,n,T,2). Equality of cap and cup totals also follows by reversing the labels.

## Cross and packet families

A cross length s is in [max(2,k+2−B), min(k,A)]. With M=max(s,k+2−s), its weighted contribution to all pairs lexically before (a,c) is

    C(n−M+2,2)−C(n−M+2−a,2)+max(0,c−a−M+1).

Count earlier first coordinates using triangular numbers, then earlier last coordinates at fixed a. Split s at floor((k+2)/2). On both sides M traverses a consecutive interval, so another hockey-stick eliminates the sum. A packet tuple starts at six times its ordinary lex rank among increasing 4-tuples, given by the standard skipped-combination sum.

The saved exact replay compared 66,692 pair, 158,420 triple, 33,346 cross starts and 237,336 quartet starts. The target (n,k,A,B)=(32,7,7,6) has 141,908 cap, 114,557 cup, 1,919 cross and 215,760 packet rows. The five family offsets are [0,141908,256465,258384,474144], reproducing the audited target. This replaces the constructed prefix arrays in the address proof with short finite-sum identities and makes the header count a small arithmetic theorem. External byte loading, formula equality in Lean, and the SAT refutation remain separate tasks.

The replay also checks the three core identities directly by finite sums on 10,810 parameter triples. Its binomial implementation uses BigInt internally and verifies safe conversion.

    sha256sum -c SHA256SUMS
    node replay.cjs
