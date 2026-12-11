# Order-17 oriented-clique formalization

The certified computation gives maximum order 16. Lean proves `upper17` and
checks the witness `known_lower16`. PR [#39](https://github.com/Aafimalek/novel-discoveries/pull/39)
is open on `research/degree-five-oriented-cliques`. This checkpoint dates
from 11 December 2026.

## Graph reduction

* `order17_numbered_case` proves that every order-17 example reaches a
  numbered row. The same arrays used to look up the row have 58 and 195
  entries. The proof exhausts the integer allocation search and checks
  each permitted side-preserving relabeling in Lean.
* `order17_pinned_row` realizes a row on actual vertex labels, including
  all internal arcs, continuation counts, the literal order of all
  twelve exterior masks, and outdegree order within equal masks.
* `row_budget` counts flags on the actual exterior vertices and
  identifies the residual nonanchor route cap. `order17_repeatWeight`
  proves the weighted identity over unordered pairs.
* `baseAssertions_true` proves that the graph assignment satisfies
  the full base assertion list. A fresh checkout built these modules
  with Lean 4.19.0, printed the axiom audit, and compared all 111,925
  source assertions with the original generator.
  [Clean build and comparison](https://github.com/Aafimalek/novel-discoveries/actions/runs/48784432667)
* `order17_baseCNF` constructs a satisfying DIMACS assignment for the
  Lean-generated base CNF of that numbered row. Its local axiom audit
  lists `[propext, Classical.choice, Quot.sound]`. The compiler allocates
  the true constant, atoms, and gates in traversal order, including the
  interleaved threshold updates of the Python generator. From the
  package directory, run `lake build`, then
  `PYTHONPATH=order17 lake env python order17/leanpass/evidence/check_base_cnf.py`
  for a literal-by-literal comparison across the entire base table.

## Certificates

* The kernel checked refutations of the complete original inputs for all
  147 unit cases and all 16 final branches. The image of the original
  DIMACS in each theorem contains every clause. The printed axiom lists
  are `[propext, Quot.sound]`.
  [Unit cases](https://github.com/Aafimalek/novel-discoveries/actions/runs/48726993220)
  and [final branches](https://github.com/Aafimalek/novel-discoveries/actions/runs/48726281661).
* Three additional batches check the 52 pilot and 26 cube certificates,
  generate new certificates for 37 base and 18 strengthened search rows,
  and directly refute base inputs for the three one-out rows (1,6),
  (1,7) and (1,19). These three rows are the only written exclusions
  outside the union of the 202 unit, base and strengthened parent rows.
  Consult each job's final axiom output for its verified branches.
  [Pilot and cube replay](https://github.com/Aafimalek/novel-discoveries/actions/runs/48781869850),
  [base and strengthened search](https://github.com/Aafimalek/novel-discoveries/actions/runs/48782455593),
  [one-out replay](https://github.com/Aafimalek/novel-discoveries/actions/runs/48784079080).
* The block driver accepts `--output DIRECTORY` to retain importable,
  uniquely named Lean modules. Input and proof SHA-256 hashes are
  printed with the replay. Source hashes are in
  `degree-five-oriented-cliques/order17/leanpass/SHA256SUMS`.

## Remaining dependencies of upper16

1. Derive the complete weighted branch enumeration from the graph
   identities. Cover the residual hard cubes under permutations of
   equal-mask exterior vertices and verify the special weighted
   constraints for (1,16,1). Check the two written one-out exclusions
   or discharge their rows directly with certificate proofs.
2. Instantiate the compiler on the strengthened, surplus and cube
   generators and prove satisfiability of their additional assertions.
   The current graph-to-DIMACS theorem covers the base generator.
3. Identify each generated Lean formula with the exact certificate
   input inside Lean and assemble the refutations by row, branch and cube.
   Keep the external DIMACS equality checks as reproducibility evidence.
4. Compose the exhaustive exclusion with `upper17`, rebuild in a fresh
   checkout, and run `#print axioms` on the unconditional `upper16`.

The Lean development and replay tooling were developed with OpenAI assistance
at Aafi Khan Malek's direction.
