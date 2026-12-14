# Order-17 oriented-clique formalization

Lean proved the exact maximum of 16 on 15 December 2026. The
[final proof](../../degree-five-oriented-cliques/order17/profile/Upper16.lean)
establishes `upper16`, `no_order17` and `maximum16`. PR
[#39](https://github.com/Aafimalek/novel-discoveries/pull/39)
uses the branch `research/degree-five-oriented-cliques`.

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
  uses the premise `∀ job ∈ ledger, job.formula.Unsat`.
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

## Linked proofs

All 299 standalone input refutations have passed. The
[pilot and cube retries](https://github.com/Aafimalek/novel-discoveries/actions/runs/48977034980)
completed the last 18 inputs. The
[graph reduction build](https://github.com/Aafimalek/novel-discoveries/actions/runs/48981796382)
also passed. The indexed proofs below connect the two results.

`Order17Indexed.lean` defines `Refuted i` using the program at position
`i` of Lean's own ledger. The compiler transition proof tracks the
exact fresh literals, names and emitted clauses. For large counting
assertions, `Order17CountTrace.lean` tracks each level between chunks.
`Order17TreeSupport.lean` checks every selected RUP premise against these
outputs. The empty clause then proves `Trace<i>.refuted : Refuted i`.
An incorrect prefix choice, clause address, subproof or transition fails
kernel checking. No hash comparison appears in the Lean deduction.

The [link inventory](../../degree-five-oriented-cliques/order17/profile/linked.tsv)
covers all 299 indices, including 294 hosted checks and five local checks.
Its run and job numbers identify
the successful replacements for interrupted jobs in the initial runs.
The five local indices 8, 35, 110, 188 and 204 were imported together
and audited against the clean package build.

The command `python order17/profile/rebuild_sources.py "$fresh"` printed
`Rebuilt 76 source modules` with Lean 4.19.0. Only external dependency
caches were reused. The first combined check of 190 indexed proofs
against this build printed `Audited 190 linked indices`. Every range
had the axiom list `[propext, Classical.choice, Quot.sound]`. SHA-256
of that generated source is
`a9e3ff48e6dff3af552b6ad5077557670fc6b854e91c4dcb68a7309318126225`.

The initial distributed runs cover the
[147 unit cases](https://github.com/Aafimalek/novel-discoveries/actions/runs/49111276018),
[58 search cases](https://github.com/Aafimalek/novel-discoveries/actions/runs/49111766147)
and [94 archive cases](https://github.com/Aafimalek/novel-discoveries/actions/runs/49112433585).
Use the [replay instructions](../../degree-five-oriented-cliques/order17/profile/README.md)
to collect the modules, check hashes, and re-import completed ranges in
Lean 4.19.0. The first hosted group passed the local import audit with
`lake env python order17/profile/audit_links.py "$links"`. For the first
13 indices from group 2, the command printed

```text
'checkedRange98To109' depends on axioms: [propext, Classical.choice, Quot.sound]
'checkedRange200To201' depends on axioms: [propext, Classical.choice, Quot.sound]
'checkedRange282To283' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The local run of `audit_links.py "$build" 0 1 2 3 4 5` printed
`'checkedRange0To6' depends on axioms: [propext, Classical.choice, Quot.sound]`.
SHA-256 of this generated range source is
`5736ca49ae2a149b10c57b2d1e7678760eb1bce18d540781f6d43a17a47d1698`.

Do not add local and hosted counts without deduplicating ledger indices.
The first local prototype for row (1,1) used 445 transitions and 146
selected premises. Its hashes are below.

## Final build and audit

With the fresh project modules and external dependencies on `LEAN_PATH`,
`python -u order17/profile/assemble_ledger.py --build "$links"` exited
with code 0. It verified 9,078 module hashes across the 299 indices and
compiled the unconditional theorem. The [recorded Lean output](../../degree-five-oriented-cliques/order17/profile/Upper16.audit.txt)
ends with the result of `#print axioms DegreeFiveOClique.upper16`.

```text
'DegreeFiveOClique.upper16' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The SHA-256 of `Upper16.lean` is
`0e4ddb4ce379bba502061957506a97bd99517c8ffe88ec498a0eb17a42534043`.
The SHA-256 of `linked.tsv` is
`55769f1bc01957f7d02fa4aa754e6c8382a2136b501eb2e6d71787fbc86c400c`.

## First local linked proof hashes

| File | SHA-256 |
| --- | --- |
| Raw DIMACS | `5edffccd37661ee2653eaa510e7de2f4cee7a705fad2d0b9fdb36b44de7a3b62` |
| Compact DIMACS | `e5d70858dd4e2ab580a5bfb8f96d72bb696d18e8f1f09fbed3df79f39b5c5ff1` |
| Compact LRAT | `945c0f133379b646f340c1c617eb07137e9b7fafd03cae8d9e5c6e93f1a55908` |
| Order17_baseRaw11_Block0.lean | `c48bb45345e8159bd29235c4eb0c53019c7494dbe00e954173c9a48c60e2189d` |
| ClosedRow11.lean | `677848059e02065ddd026839374463830914db87aceb4a9e4689828b4c9743f4` |

The Lean development and replay tooling were developed with OpenAI assistance
at Aafi Khan Malek's direction.
