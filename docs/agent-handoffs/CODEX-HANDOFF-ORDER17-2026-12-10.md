# Order-17 oriented-clique formalization

PR [#39](https://github.com/Aafimalek/novel-discoveries/pull/39) stays on
`research/degree-five-oriented-cliques`. The certified computation yields
maximum order 16. The unrestricted kernel theorem is still `upper17`
and the separately checked witness is `known_lower16`.

## Checks and current entry points

- The fresh Lean 4.19.0 build and axiom audit passed in
  [Actions](https://github.com/Aafimalek/novel-discoveries/actions/runs/48530573433).
  Both established bounds depend only on `propext`, `Classical.choice`,
  and `Quot.sound`. Run `bash replay.sh` in the package to replay the
  proof modules and the bundled final-branch pilot cores.
- `order17_sortedPinnedCases` places the degree-four vertex at zero,
  puts its four neighbors into the two side blocks, and sorts the
  exterior by mask and then outdegree. `maskCode_testBit` connects the
  integer masks to directed continuation bits. `continuationDegree_budget`
  gives the necessary anchor-count inequality, and
  `order17_discrepancyIdentity` gives the signed surplus identity.
- `Order17Encoding.lean` proves the raw coverage, no-opposed-arcs,
  and degree-five assertions. The `CaseCNF` modules prove gate,
  threshold, and unit-preprocessing soundness.
- All 16 archived final LRAT traces replayed with Lean executables.
  The workflow checks regenerated input bytes and records SHA-256
  hashes. The memory-heavy `(2,178,1)` branch uses sparse RUP propagation.
  [Certificate replay and kernel checks](https://github.com/Aafimalek/novel-discoveries/actions/runs/48526855541)
  record the branch-by-branch results. The kernel proof driver consumes
  dependency cores and emits auditable theorems. The two bundled cores
  and the raw input transport commands are in the
  [certificate notes](../../degree-five-oriented-cliques/order17/leanpass/README.md).
  Fourteen final dependency cores passed the kernel checks. The two
  remaining final-branch kernel replays are `(2,178,1)` and `(2,178,2)`.
  The local explicit proof of `(2,178,2)` was stopped at its memory
  limit. Both branches have successful executable LRAT replay.
- With `lift_core.py ... --full`, the transported proof for `(2,50,2)`
  also passed sparse Lean executable replay against the complete
  regenerated raw branch with
  `c VERIFIED (336707 clauses, 509 LRAT actions)`. The bundled kernel
  proof and the raw dependency-core proofs concern the clauses in
  their respective cores.

## Gaps before an unconditional order-16 theorem

1. Verify that every normalized graph has a representative among the
   253 tabulated `(side, internal arcs, masks, continuation counts)`
   cases. In particular, formalize the lexicographic choice under
   permutations within the two neighbor blocks and show that the
   enumeration returns that representative. The Python census
   verifies 58 and 195 counts.
2. Prove the remaining branch reductions in Lean. This includes the
   weighted possibilities enumeration, the two specialized one-out
   exclusions, the residual hard-cube cover, and the handling of
   tied-mask permutations in those cubes.
3. Prove that the graph-derived assignment satisfies the exact
   generated raw CNF for each branch. The individual coverage,
   cardinality, gate, and preprocessing lemmas are available. The
   equality with the generators' variable numbering, pinned and
   strengthened constraints, and clause ordering remains to be
   checked. Link every extracted core to its raw branch CNF within Lean.
4. Assemble the entire ledger in Lean, including the earlier 238
   patterns and their archived, mathematical, or split evidence. The
   147 historical unit cores and the extra isolated cores do not cover
   all of that ledger. Compose the resulting absence theorem with
   `upper17`, rerun the clean build, and audit the new unconditional
   theorem for extra axioms.

The Lean work and replay tooling were developed with OpenAI assistance
at Aafi Khan Malek's direction.
