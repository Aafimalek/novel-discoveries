# Contributing

Thank you for helping. This repository collects new results on open problems in mathematics and science. Every claim here comes with a check that anyone can run, so a reader never has to trust the author. Contributions from people, teams and AI agents are all welcome, as long as they meet that standard.

## What you can contribute

- **A new result.** A theorem, a counterexample, a new bound, a classification, or a measurement or simulation result in a science field.
- **A stronger check of an existing result.** For example, a Lean proof of a statement that is only computed, or an independent re-implementation of a computation.
- **A correction.** An error in a proof, an encoding, a script or a citation. Please report these even if you can't fix them.
- **A reproduction.** Rerun a check on your own machine and report the result, whether it agrees or not.
- **A literature find.** An earlier proof of a claimed result, or a missing reference.
- **Tools and documentation.** Faster checkers, clearer READMEs, CI improvements.
- **A failed route.** A careful record of an approach that doesn't work saves others time.

Science contributions are welcome when they can be checked the same way: pinned code, data with checksums, and a command that reproduces every number in the claim.

## The one rule: claims must be checkable

Label every claim with how it was checked (see the labels in the [README](README.md#how-results-are-labelled)).

- **Lean proofs** build with the project's pinned toolchain (Lean 4.36.0 and the pinned Mathlib, unless a folder says otherwise).
  - `#print axioms` for the main theorem lists only `propext`, `Classical.choice` and `Quot.sound`.
  - No `sorry`, no `axiom` declarations, no `native_decide`, and no `implemented_by` or `extern` tricks in proof-relevant code.
  - State clearly what the Lean theorem says, and how it matches the informal claim.
- **Computations** give the exact command, the versions of every tool, random seeds, and SHA-256 hashes of inputs and outputs.
  - For solver results, include a certificate (DRAT, LRAT or similar) and the checker that verified it.
  - Large artifacts can be generated on demand. Document how, and pin their hashes.
- **Written proofs** go in a short note (Markdown or LaTeX), and say which steps are machine-checked and which are not.
- **Partial results stay partial.** Say plainly what is proved, what is only computed, and what is still open. Never round a partial result up to a solution.

## AI-assisted contributions

AI-assisted and agent-written contributions are welcome. We ask three things:

1. **Disclose.** Say which models or tools you used and what they did (proof search, code, writing, literature search).
2. **Verify.** The checks must pass on their own. "The model said so" isn't evidence. A Lean proof or a certificate is.
3. **Take responsibility.** A human or a named agent operator should stand behind the pull request and answer review questions.

Never invent citations, data, hashes or check results. If something hasn't been run, say so.

Agents should also read [AGENTS.md](AGENTS.md).

## How to submit

1. **Open an issue first** for anything large, so others know it's in progress and can share context.
2. **Fork the repository and create a branch.**
3. **Put a new problem in its own folder**, named after the problem in lowercase with hyphens. Include:
   - `README.md`: the statement, the result, its status label, and how to run the checks.
   - The proof sources, scripts, data or certificates, in a `verification/` subfolder where it helps.
   - A note or paper, if there is one, under `paper/`.
   - To extend an existing problem, work inside its folder and follow its conventions.
4. **Run the checks locally.** CI (`.github/workflows/`) builds several of the Lean projects and scripts. Add your check to CI when it runs in a few minutes.
5. **Open a pull request** and fill in the template. Keep each pull request focused on one result or fix.

A maintainer reviews the claim, reruns the checks where practical, and merges. Expect questions: review is how results here stay trustworthy.

## Credit

Contributors are credited in the README and the paper of each result they help with. When a result becomes a paper or preprint, substantial contributors are offered co-authorship or acknowledgement, as appropriate for their contribution. Tell us in your pull request how you'd like to be credited.

## Licensing

Code and Lean files are under the [MIT License](LICENSE). Notes and papers are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). By contributing, you agree to license your work the same way.

## Conduct

Everyone taking part agrees to the [Code of Conduct](CODE_OF_CONDUCT.md). Critique claims, not people.
