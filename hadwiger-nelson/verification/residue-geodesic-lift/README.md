# A characteristic-three norm graph and a geometric lift

Let $t$ be the class of $X$ in $F=\mathbb F_3[X]/(1+X+\cdots+X^6)$. This is a field of order 729 because the order of 3 modulo 7 is 6. For the Frobenius involution $\bar r=r^{27}$, we have $\bar t=t^{-1}$. The residue graph on $F$ joins $a,b$ if $(a-b)\overline{(a-b)}=1$.

The quotient has chromatic number at least five. Its 28 unit steps are the pairs $\pm d$ for 14 directions. An additive character with label $a\in\mathbb F_3^6$ has eigenvalue $3k(a)-14$, where $k(a)$ counts directions whose coefficient vector has dot product zero with $a$. Each pair contributes 2 for a zero dot product and $-1$ otherwise. The additive characters form an orthogonal basis, so the exact enumeration of all 729 labels proves that the least eigenvalue is $-8$. Write the indicator of an independent set of size $s$ as its constant part plus a zero-sum vector. For the adjacency matrix $A$, the resulting lower bound on its quadratic form is $28s^2/729-8(s-s^2/729)$. Independence makes the form zero, hence $s\le162$. Four such classes cover at most 648 vertices.

For the geometry use $\zeta=e^{2\pi i/42}$, and reduce its coefficients modulo three with $\zeta\mapsto-t^{-1}$. Indeed, $\Phi_{42}(X)\equiv\Phi_{14}(X)^2\pmod3$ and $-t^{-1}$ is a primitive 14th root. Conjugation agrees on the generators, and denominator seven is invertible. The replay uses one signed pair of exact unit step representatives per residue direction, taking the first available with the smallest numerator coefficient $\ell_1$ norm and then lexicographic order among first-order-pole directions. It follows shortest paths from zero in the residue graph to choose one geometric lift per residue, then adds the 28-neighbor star at each lift. All unit edges between the resulting points are included using the [complete denominator-seven catalogue](../g449/prime-seven-catalogue/README.md).

The replay verifies a connected induced unit-distance graph with **10,094 points, 38,346 edges and 34 unoriented edge directions**. Every residue edge occurs as the image of at least one geometric edge. The supplied vector is a proper **four-coloring** of the lift, checked by looking for same-color translations independently of the solver and its edge list. Three colors are impossible by the independently checked certificate below. Thus this edge-surjective geometric lift uses exactly four colors while its residue graph requires at least five. The finite computation and the written spectrum argument leave the plane bounds open.

The three-color CNF has one variable per vertex and color. Each vertex receives at least one color, and each edge forbids its endpoints from sharing any color. A satisfying assignment would give a three-coloring by choosing one assigned color per vertex. The generated formula has 30,282 variables and 125,132 clauses. `drat-trim` independently verified the refutation and found a core with 1,303 input clauses and 73 derived clauses, all reverse unit propagation. A second independent checker, `lrat-check`, accepted the converted LRAT. The certificate and geometry argument are computational and written, respectively.

## Replay

Use Python 3.13.17. The solver-free verifier requires only the standard library. The witness search used `python-sat==1.8.dev24` with its bundled CaDiCaL 1.9.5. The Windows CPython 3.13 solver extension used in the run had SHA-256 `13e3c51acbed2dfac72d0c35dbb552eb2936624693ee3bc456354b514afa37c2`.

```sh
sha256sum -c SHA256SUMS
python3 replay.py --verify colors-4.json
python3 replay.py --solve 4 --conflicts 12000 --write /tmp/lift-colors-4.json
python3 replay.py --three-color-cnf /tmp/lift3.cnf
drat-trim /tmp/lift3.cnf three-color.drat -L /tmp/lift3.lrat
lrat-check /tmp/lift3.cnf /tmp/lift3.lrat
```

Use `drat-trim` and `lrat-check` built from `marijnheule/drat-trim` at `2e3b2dc0ecf938addbd779d42877b6ed69d9a985`. To regenerate the DRAT, run `cadical --no-binary -c 12000 /tmp/lift3.cnf /tmp/lift3.drat` with CaDiCaL 2.1.2. The recorded run used the Windows binary bundled with Lean 4.36.0, SHA-256 `86eac1820396f4cd8b052f9596e41533fe6d561fee2fb161460215ecf6cf60f6`. It returned exit 20 after 165 conflicts.

The input code and catalogue come from commit `57cf1073edd61ac9a6ad4585b3db495dbe16c089`. `SHA256SUMS` uses LF checkouts. The replay log records the hashes of the generated graph, CNF, LRAT and checker binaries.

## Two shortest-path sections

Using both orders of the residue steps for breadth-first search gives 1,014
distinct geometric star centers. The union lifts to a connected induced
unit-distance graph with 14,419 points, 58,416 edges, and 38 unoriented
directions. It witnesses all 10,206 quotient edges. An independent
translation check verifies the four-color class sizes
3,975, 3,488, 4,467, and 2,489. Three-colorability of this exact graph is
refuted by the checked 43,257-variable, 189,667-clause CNF. The refutation
uses 104 derived clauses after trimming, each reverse unit propagation.
Thus the two-section graph also has chromatic number four.

```sh
python3 replay.py --reverse-section --verify double-section-colors-4.json
python3 replay.py --reverse-section --three-color-cnf /tmp/lift-double-3.cnf
drat-trim /tmp/lift-double-3.cnf double-section-three-color.drat -L /tmp/lift-double-3.lrat
lrat-check /tmp/lift-double-3.cnf /tmp/lift-double-3.lrat
```

Use the same Python and checker versions as above. The four-color search
used `--reverse-section --solve 4 --conflicts 12000`. The DRAT generation
used `cadical --no-binary -c 12000 /tmp/lift-double-3.cnf /tmp/lift-double.drat`.
The exact inputs and independent check results are in
`double-section-replay.log`.
