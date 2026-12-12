# Order-17 oriented-clique formalization

The certified computation gives maximum order 16. Lean proves `upper17` and
checks the witness `known_lower16`. PR [#39](https://github.com/Aafimalek/novel-discoveries/pull/39)
is open on `research/degree-five-oriented-cliques`. This checkpoint dates
from 12 December 2026.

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

* `order17_branch_cover` checks the 253 row plans and derives the
  112 allowed exterior histograms across all 48 subdivided rows from
  counts, signed balance, residual caps and weight bounds. The proof
  uses the raw base refutations for three one-out rows instead of
  relying on written exclusions.
  [Fresh build and full base comparison](https://github.com/Aafimalek/novel-discoveries/actions/runs/48977993298)
* `strongCNF_sat` covers the shared degree tests and conditional
  productivity bounds. The 18 original strengthened CNFs matched
  the complete Lean DIMACS streams in a
  [clean build](https://github.com/Aafimalek/novel-discoveries/actions/runs/48978627378).
  Run `lake env python order17/profile/check_search_cnf.py strong`.
* `surplusCNF_sat` proves satisfiability for a matching branch with
  the exact repeat cap and histogram. `order17_cube_cover` uses 174
  checked permutations to cover the admissible selections of paths.
  `weighted_true` proves the special Boolean weight test in (1,16,1).
  The cube generator drops the ordering condition on tied masks.
  The base, strengthened and ordinary surplus generators keep it.

* `covered_cube_sat` transfers the actual graph through an equal-mask
  permutation and constructs the full cube assignment, including
  the extra named threshold tests in the exceptional case.
* In `Order17Ledger.lean`, `ledger_size` checks 299 leaves. The inventory
  consists of 147 unit, 40 base, 18 strengthened, 52 pilot, 16 final
  and 26 cube inputs. `order17_ledger_sat` proves an arbitrary candidate
  satisfies at least one generated formula. `bound_of_ledger_unsat`
  takes the remaining premise `∀ job ∈ ledger, job.formula.Unsat`.
  Local `lean -j 1 Order17Ledger.lean` with the package search path and
  compiled imports printed `[propext]` for the size proof and
  `[propext, Classical.choice, Quot.sound]` for both reductions.

## External formula comparisons

Local runs of `python order17/profile/check_search_cnf.py surplus`
and `python order17/profile/check_search_cnf.py cube` in the Lean 4.19
package environment matched all 68 surplus and 26 cube formulas.
SHA-256 of the ordered binary digests, respectively, was
`330ee605ec354adfccd51e2ec3bf550a644fe3c18aff234df4345da22d06950b`
and `e3cdf58959b10a59b80b0fd10e1d22285f5a0612b9edb3e2dfa1fd754f559bd3`.
These comparisons are reproducibility evidence only.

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

1. Finish the [pilot and cube retries](https://github.com/Aafimalek/novel-discoveries/actions/runs/48977034980).
   The initial run verified 47 pilot and nine cube branches before
   several shards hit the 340-minute limit. The retries use one job
   per unfinished branch and import only the necessary earlier facts.
   Four more pilot checks passed in the retry as of 13:54 UTC on Dec 12.
2. Connect the kernel refutations to the generated ledger formulas.
   `Order17Support.lean` proves it suffices to check the occurrence
   of every selected premise and discards intervening DIMACS rows.
   Run `lake env python order17/profile/check_support.py` for the (1,1)
   smoke test. The compact 146-clause refutation and two negative tests
   passed. `supportConditional` still takes an occurrence premise for
   `baseCNF 1 table1[1]`. This is the first concrete linkage gap.
   A direct kernel comparison of the two full CNFs exceeded local
   memory. `Order17CompilerSteps.lean` now proves `snapshot_unsat`
   from individually checked assertion transitions and clause locations
   within their output blocks. Its axiom list is `[propext, Quot.sound]`.
   The [indexed replay](https://github.com/Aafimalek/novel-discoveries/actions/runs/48983306456)
   runs `lake env python order17/profile/link_unit.py 1 1 1 "$build"`.
   Local checks of the generated modules printed
   `'Trace1.occurrences' depends on axioms: [propext]` and
   `'Trace1.snap2' depends on axioms: [propext, Classical.choice, Quot.sound]`.
   The latter is only the first two steps of 445. Check the full
   `Trace1.refuted` before counting this row. The other 298 rows
   also need linked proofs. The [instructions](../../degree-five-oriented-cliques/order17/profile/README.md)
   describe replay and assembly. Large single assertions may still
   require finer subdivision.
3. `Order17Indexed.lean` checks the conversion from 299 indexed
   refutations to the ledger premise. The assembly script's `--test`
   mode printed
   `'DegreeFiveOClique.assembly_test' depends on axioms: [propext, Classical.choice, Quot.sound]`
   with an explicit hypothesis `∀ i < 299, Refuted i`.
   Its `--build` mode rejected a directory missing the 299 links.
   Rebuild all dependencies from source and run the unconditional
   assembly and `#print axioms` audit once all links are present.

The Lean development and replay tooling were developed with OpenAI assistance
at Aafi Khan Malek's direction.
