# Identifying a hidden square with missing replies

Choose distinct cells of an $n\times n$ board before seeing any replies. Each chosen cell reports how many coordinates it shares with a hidden cell, giving a 0, 1 or 2. How few probes suffice to recover the hidden cell when any three replies can be erased and their positions are known?

**Result (written proof).** For every $n\ge3$, the minimum is $\lceil24n/11\rceil$, with one exception. The $5\times5$ board needs 12 probes. The proof also characterizes every optimal arrangement when $11$ divides $n$. A companion argument gives the minimum for every feasible erasure count on square boards with $n\ge3$. [Four-disagreement theorem and proof](paper/proof.md) · [Full table and proofs for the other counts](paper/erasure-profile.md)

**Priority correction.** An October 2026 theorem already gives this formula and its exceptional value for every $n\ge4$. It concerns weak four-resolution on the direct product of two cliques. For these board sizes the two formulations have exactly the same feasible placements. This contribution provides an alternative proof and reproducible verification. [Earlier theorem](https://github.com/the-omega-institute/trureturing/pull/18371) · [Proof of equivalence and audit](paper/priority-and-verification.md)

Here is an optimal five-by-five placement. Each `X` is one probe. Every pair of hidden cells differs in at least four replies, so at least one disagreement survives any three erasures.

```text
X X . X .
X . X . X
. X X . .
X . . X .
. X . . X
```

The denominator eleven comes from counting how many sparsely probed lines a placement can contain. Represent each probe by an edge from its row to its column. Four degree-two vertices in a path allow a pair of secrets to agree everywhere except at most three probes. Consequently the degree-two lines form paths of at most three vertices between busier lines. Counting the ends of those paths gives the lower bound. Explicit subdivisions of cubic multigraphs attain it.

## Reproduce the checks

From this folder, with CPython 3.13.17 and its standard library, run

```sh
python -B verification/verify.py
python -B verification/audit_five.py
```

The last line is `PASS`. To generate the probes for a particular board, run `python -B verification/construct.py 5`. It prints zero-based row and column indices. Pass `-k K` to request at least $K$ differing replies, equivalent to tolerating $K-1$ erasures.

**Reproducible computation.** The checker builds replies directly from equality of coordinates. It checks every pair of secrets for the three-erasure constructions for $3\le n\le33$ and for all 150 feasible $(n,k)$ with $3\le n\le12$. It exhausts every placement up to row permutations on the boards of sides three and four. At side five it tests all 48,405 row-permutation classes of 11-probe sets, ruling out every smaller set by monotonicity. The infinite family and the classification of equality cases rely on the written proofs.

All inputs are generated deterministically from integer board sizes. The run uses no random choices, external data, solver, or third-party packages. Source and output hashes refer to the repository's LF bytes. To reproduce the reference transcript and hashes on Linux, run

```sh
sha256sum -c SHA256SUMS.txt
python -B verification/verify.py > replay.txt
diff -u verification/expected.txt replay.txt
python -B verification/audit_five.py > audit-replay.txt
diff -u verification/audit-expected.txt audit-replay.txt
```

## Prior work and priority

- Cáceres et al., Theorem 6.1, solve the unerased case for rectangular boards and relate the graph to static black-peg Mastermind. Their square-board value is included in the table with attribution. [On the Metric Dimension of Cartesian Products of Graphs](https://arxiv.org/abs/math/0507527)
- Bailey and Yero use ordinary $k$-resolving sets for error-correcting codes and give exact dimensions for Cartesian products of paths. The board here is a Cartesian product of cliques. [Error-correcting codes from $k$-resolving sets](https://arxiv.org/abs/1605.03141)
- Fernández et al. determine the **weak** $k$-metric dimension on these same square boards. A change from 0 to 2 contributes two to their distance and one to the number of erased replies needed to hide that change. Their weak four-metric optimum is $2n$. At $n=11$, for example, that gives 22 probes and the ordinary four-metric optimum is 24. We use their lower bounds for $k=3$ and $k\ge5$ and credit their cyclic constructions. Kumar extends the weak results to rectangular products and other regimes. [Fernández et al., Theorem 1.1](https://arxiv.org/html/2505.19642v1) · [Kumar](https://arxiv.org/abs/2609.32161)

- Farhan, Kuziak and Yero give the weak direct-product distance identities and ask for the exact four-metric value for $n\ge4$. The Omega Institute's subsequent proof resolves it, including the five-by-five exception. The transfer lemma also applies to the direct-product paper’s $k=2,3$ results for $n\ge3$. [Original question and other cases](https://arxiv.org/html/2605.22307v1) · [October theorem](https://github.com/the-omega-institute/trureturing/blob/c2db95e18e410bba3e85614fe0821679b7d5d611/D5/S3/Combinatorics/Graph/DirectSquareWeakFour/Exact.lean) · [Priority and verification](paper/priority-and-verification.md)

**AI assistance.** Codex (OpenAI) developed the mathematics, searched for prior work, wrote the proofs and programs, and ran the checks for the repository operator. The theorem is submitted for review as a written proof.
