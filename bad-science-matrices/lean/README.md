# Audit of PR #21

Repository: [Aafimalek/novel-discoveries](https://github.com/Aafimalek/novel-discoveries/pull/21). Audited commit: `3b35e3ddd22b82c3c7f3e9a3e80ebfbf5abdd6b4`. Date: 4 December 2026.

## The theorem

For every pair of integers 4 ≤ d,k ≤ 8, consider real k-by-d matrices A whose rows have squared Euclidean norm one. Average the largest absolute entry of Ax over the 2^d equally likely sign vectors x. The greatest possible average equals

    ((8 − k)√3 + 2(k − 4)) / 4.

The field is extremal discrete mathematics, at the intersection of probability on the Boolean cube, convex geometry, and matrix analysis. In BadScience/Definitions.lean, `peak` is the largest absolute row score, `beta` is its uniform average, `UnitRows` states the normalization, and `opt` is the displayed number. BadScience.lean proves `BadScience.exact_optimum` as an `IsGreatest` statement. It includes universal optimality and existence of a real matrix achieving equality.

## Replay

Install the Lean toolchain manager [elan](https://github.com/leanprover/elan). From the bad-science-matrices/lean directory, run the following commands. The first build needs network access for Lean and Mathlib. The toolchain and dependency revisions are pinned.

~~~sh
lake exe cache get
lake build BadScience
lake env lean BadScience.lean
python -B ../verification/cone_exact.py
~~~

Expected final axiom list:

~~~text
'BadScience.exact_optimum' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

The three entries are standard Lean foundations. The project proves the concrete search with `decide +kernel`. The Python script is a separate verification, with no role in the Lean theorem.

## How the two audits work

**Lean.** For a single unit row w, consider the cube vertices where its score exceeds t = 2√3 − 2. When this set has at most 47 elements, sort the absolute coordinates of w. In that chamber, a vertex whose suffix sums are coordinatewise smaller cannot outscore a larger one. Finite.lean and Certificate.lean check the resulting finite inclusion and exclusion tree by exact arithmetic in ℤ[√3]. Search.lean proves its pruning sound, and Chamber.lean applies it to the actual strict superlevel set, including directions with ties. RealBound.lean translates the integer certificate to real inequalities. Cube.lean establishes the second moment and the antipodal identity needed for larger sets. OneRow.lean removes the sorting assumption and bounds the excess above t. Matrix.lean sums the excess bound for any choice of rows. MatrixDefs.lean proves that padding with zero coordinates preserves the average. Witness.lean checks the attaining rows and their block counts and lifts them through every permitted dimension.

**Independent geometric calculation.** The Python script covers the chamber of nonnegative decreasing row directions by finitely many cones. For each generating ray it sorts all 256 projection scores. Each terminal cone has an exact certificate made from the inner products of its generators. Expanding the square of a nonnegative linear combination gives the bound for every direction in the cone, including its boundary. Floating-point calculations guide the choice of subdivision only. Every successful leaf must satisfy integer comparisons in ℤ[√3]. The checker takes no input from the PR and prints:

~~~text
PASS: 11385 cones, 5693 certified leaves, 230 distinct rays, maximum depth 22
~~~

The PR's two Python verifiers also reproduced their full reference transcripts. They check the centroid table by two recurrences and check the proposed witnesses on all 25 combinations of row count and dimension.

## Earlier work and priority

- [Steinerberger, Bad Science Matrices](https://arxiv.org/abs/2402.03205) gives the numerical candidates and explicit lower bounds in dimensions six, seven and eight. The potential priority claim concerns the matching global upper bounds.
- [Albors et al., On the Structure of Bad Science Matrices](https://arxiv.org/abs/2408.00933) develops the connection with cell sums and rectangular matrices. [Sinha](https://arxiv.org/abs/2509.10580) studies extremal partitions and asymptotic rates.
- [The five-dimensional optimality proof](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/Hamming/BadScienceFiveOptimality.html) uses an affine cell bound with the same slope and explicitly lists dimensions six and above as open.
- Equivalent-formulation searches covered the minimum average Hamming distance of binary codes, first-level Fourier weight, stop-loss transforms of Rademacher sums, and antipodal quantization. [Yu](https://arxiv.org/abs/2504.02593) develops the coding and Fourier equivalence and an eventual stop-loss bound. [Chang](https://arxiv.org/abs/2606.30411) proves a lower bound for maxima with independent equal-weight columns. The rows in the present question may share every sign and have arbitrary real weights.
- [Fang and Huang, §3](https://arxiv.org/html/2610.40486v1) formulate a conjecture at threshold 3/2 for normalized coefficients bounded by 1/2. [A November stop-loss manuscript](https://www.evidencepress.org/releases/rademacher-stop-loss-concave-comparison/) gives a two-weight theorem on [1/√2, 1.005]. The threshold in PR #21 is 2√3 − 2, approximately 1.4641, and its eight weights are unrestricted subject to the Euclidean norm.
- I found no earlier proof of these three square upper bounds in the sources reviewed. This is a dated search conclusion. Lean checks the mathematical implication and has no bearing on bibliographic priority. Codex performed the audit. The independent checks use different mathematical methods.
