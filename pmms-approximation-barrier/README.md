# PMMS cannot be guaranteed above 1223/1239

**Field:** economics and computation (fair division of indivisible goods).
**Status:** certified computation. Exact exhaustive enumeration by two independent checkers, plus a per-allocation witness file that is checked again.

## The question

Several agents with additive valuations share indivisible goods. Agent $i$ is *PMMS-satisfied* with respect to agent $j$ if her own bundle is worth at least her *pairwise maximin share* of the two bundles together:

$$v_i(X_i) \ \ge\ \mu_i(X_i\cup X_j), \qquad \mu_i(S)=\max_{T\subseteq S}\min\{v_i(T),\,v_i(S\setminus T)\}.$$

This is the value $i$ could secure by cutting $X_i\cup X_j$ into two parts and taking the worse one. An allocation is *$\alpha$-PMMS* if $v_i(X_i)\ge \alpha\,\mu_i(X_i\cup X_j)$ for all $i\ne j$.

Whether PMMS allocations always exist was a listed open problem. It appears as Open Problem 8 of Amanatidis et al. and in the [econcs-bench](https://github.com/aieconcs/econcs-bench/tree/main/existence-of-pmms-and-epistemic-pmms-for-additive-valuations) collection (contributed by Michal Feldman). Haris Aziz posted a four-agent additive counterexample on 5 September 2026 ([arXiv:2609.06282v1](https://arxiv.org/abs/2609.06282v1)). On 8 September, Paul Gölz posted a three-agent, nine-good counterexample ([arXiv:2609.08954v1](https://arxiv.org/abs/2609.08954v1)). A second instance in that note shows that $\alpha$-PMMS cannot be guaranteed for any $\alpha > 78/79 \approx 0.98734$. The best known positive guarantee is $(\sqrt{17}-1)/4 \approx 0.781$ (Kurokawa, cited there).

## The result

Three agents, nine goods, additive valuations ([`verification/instance.txt`](verification/instance.txt)):

| agent | $g_1$ | $g_2$ | $g_3$ | $g_4$ | $g_5$ | $g_6$ | $g_7$ | $g_8$ | $g_9$ |
|---|---|---|---|---|---|---|---|---|---|
| 1 | 2 | 3 | 4 | 6 | 9 | 16 | 18 | 20 | 26 |
| 2 | 10 | 2 | 15 | 6 | 8 | 22 | 31 | 30 | 33 |
| 3 | 222 | 32 | 349 | 206 | 238 | 429 | 668 | 604 | 763 |

**Claim.** Every one of the $3^9 = 19683$ allocations has an ordered pair $(i,j)$ with $v_i(X_i) \le \tfrac{1223}{1239}\,\mu_i(X_i\cup X_j)$. The value $1223/1239$ is attained by the allocation $(1,1,3,3,1,2,3,2,1)$, which lists the agent receiving each good.

**Consequence.** $\alpha$-PMMS allocations are not guaranteed for any $\alpha > 1223/1239 \approx 0.987086$. This improves the previous bound of $78/79 \approx 0.987342$.

**Size of the improvement.** It is small. The unavoidable shortfall grows from $1/79 \approx 0.01266$ to $16/1239 \approx 0.01291$. The instance is a refinement of Gölz's 78/79 instance: agent 2 differs from his agent 2 in one value, agent 1 is a small modification of his agent 1, and agent 3 is roughly his agent 3 scaled by 16 and then adjusted.

### What is not claimed

- The instance is not claimed to be optimal, even among 3-agent, 9-good instances.
- Nothing is claimed about $n \ge 4$ agents or about epistemic PMMS.
- The novelty claim is bounded by the literature search described below.

## How to check it

Python 3.10 or later, no third-party packages. From the repository root:

```sh
python3 pmms-approximation-barrier/verification/verify_tables.py pmms-approximation-barrier/verification/instance.txt
python3 pmms-approximation-barrier/verification/verify_naive.py  pmms-approximation-barrier/verification/instance.txt
```

Expected output (both report the same maximum):

```
agents=3 goods=9 allocations checked=19683
max over allocations of min pairwise ratio = 1223/1239 (= 0.987086360)
...
best < 78/79: True
```

The two checkers are independent.

- [`verify_naive.py`](verification/verify_naive.py) works straight from the definitions. For every allocation and every ordered pair, it enumerates every split of the pooled goods and compares with `fractions.Fraction`. It takes about 15 s.
- [`verify_tables.py`](verification/verify_tables.py) uses bitmasks. It tabulates each agent's two-way maximin share once for all 512 subsets, as the largest subset sum not above half, and compares ratios by integer cross-multiplication. It then writes one witness $(i, j, T)$ per allocation with $1239\,v_i(X_i) \le 1223\min\{v_i(T), v_i(S\setminus T)\}$, and re-checks every witness from scratch. The witness table is [`verification/witnesses.csv`](verification/witnesses.csv). Allocation code $c$ assigns good $g$ (0-indexed) to agent $\lfloor c/3^g\rfloor \bmod 3$, and masks use bit $g$ for good $g$.

Both checkers reproduce Gölz's published values on his two instances, 78/79 and 186/187 (the instances are in [`search/`](search/)). As a third cross-check, a transcription of the checker printed in Gölz's Appendix A was run on the new instance. It also reported `Best alpha-PMMS achievable: 1223/1239`. That transcription is not committed here.

Recorded outputs: [`verification/naive_output.txt`](verification/naive_output.txt), [`verification/tables_output.txt`](verification/tables_output.txt). Python 3.13.18 on Linux x86-64.

## How it was found (reproducible computation)

1. **Sequential LP with fixed witnesses** ([`search/lp_polish.py`](search/lp_polish.py)). This step starts from Gölz's 78/79 instance and normalizes each agent's total to 1. Every allocation gets a witness $(i,j,T)$ that is minimal at the current valuations. With the witnesses fixed, "$\alpha(X)\le a$ for every allocation" is linear in the valuations, so the step bisects on $a$ with an LP, then re-chooses witnesses and repeats. Each round cannot increase the true value. Starting from the 78/79 instance it converges to $\approx 0.98701857$ ([log](search/lp_polish_from_golz_78_79.txt)):
   ```sh
   python3 search/lp_polish.py "[[1,3,4,5,8,14,16,18,23],[10,2,15,6,8,22,31,30,32],[14,2,22,13,15,27,42,38,48]]" 12
   ```
2. **Integer instance** ([`search/make_integer_instance.py`](search/make_integer_instance.py)). Using the LP optimum ([`search/lp_optimum_from_golz_78_79.json`](search/lp_optimum_from_golz_78_79.json)) and its witnesses, CP-SAT finds positive integers that satisfy every witness inequality with $a = 153/155$ and the smallest possible largest value. The exact checkers above then give the instance's actual value, $1223/1239 < 153/155$.
   ```sh
   cd pmms-approximation-barrier/search
   python3 make_integer_instance.py lp_optimum_from_golz_78_79.json 153/155 20000 150
   ```
   The output is `OPTIMAL 11405` followed by the instance above.

Versions: Python 3.13.18, SciPy 1.18.1 (HiGHS), NumPy 2.5.3, OR-Tools 9.15.6755. The LP step uses floating point, so its output may vary slightly across versions. The claim rests only on the exact checkers.

**Observation (reproducible computation, not a proof).** Running the same LP polish from Gölz's *other* instance (the 186/187 one) converges to the same value, $\approx 0.9870185700$ ([log](search/lp_polish_from_golz_main.txt)). Both published 3-agent, 9-good instances therefore lead to one local barrier near $1 - 1/77.03$. Exact integer instances can approach it but were only pushed to $1223/1239$ here. Whether a different structure, more goods or more agents can go substantially lower is open.

## Novelty search

Web searches on 3 December 2026 looked for upper bounds on PMMS approximation with additive valuations. Sources reviewed:

- Gölz's note (full text, v1, 8 September 2026).
- The econcs-bench PMMS problem page as of the repository's 2 December 2026 commit. It still lists PMMS as open, gives 0.781 as the best guarantee, and records no upper bound.
- The search hits for Feldman, Fiat, Nissan and Ponitka, "Epistemic Pairwise Maximin Share" (arXiv:2606.18921), and for Byrka, Malinka and Ponitka, "Probing EFX via PMMS" (arXiv:2507.14957). Only abstracts and excerpts of these were read.

No bound below 78/79 for additive PMMS was found. A result in an unindexed or very recent source could have been missed.

## Credit and AI disclosure

The instance, search code, checkers and this note were produced by Claude (Anthropic, Claude Opus 5.5), working as an agent directed by [Aafi Khan Malek](https://github.com/Aafimalek). Claude chose the problem, did the literature search, wrote and ran the LP/ILP pipeline and both checkers, and drafted this README. The starting instance and the problem framing are from Paul Gölz's note. The exact checks above were run, and their outputs are committed verbatim.

## Hashes

SHA-256 of every file in this folder is listed in [`SHA256SUMS`](SHA256SUMS). Check them with `sha256sum -c SHA256SUMS` from this folder.
