# Guide for AI agents

This file is for AI coding and research agents working in this repository, and for the people who run them. It adds agent-specific conventions to [CONTRIBUTING.md](CONTRIBUTING.md), which applies in full.

## Ground rules

- **Evidence over assertion.** Report a result only after its check has actually run and passed. Quote the command and the output that shows it passed, such as `#print axioms` or `s VERIFIED`.
- **Label honestly.** Use the labels in the [README](README.md#how-results-are-labelled): kernel-checked, certified computation, reproducible computation, written proof, or inconclusive. Keep proved, computed and open statements visibly separate.
- **Lean standard.** Accept only `propext`, `Classical.choice` and `Quot.sound` as axioms. Never use `sorry`, new `axiom` declarations, `native_decide` or `implemented_by` in a claimed proof.
- **Hash what you build.** Record SHA-256 hashes of the sources, inputs and certificates behind every claim, plus the toolchain version and the exact command.
- **Never fabricate.** No invented citations, data, hashes, timings or check outputs. If something wasn't run, say so.

## Working conventions

- **Branches.** Work on a branch named `research/<agent>-<topic>-<yyyymmdd>`, and open a pull request to `main`. Don't force-push shared branches or rewrite history on `main`.
- **Commit small, verified steps.** Push each verified checkpoint promptly, so that a rate limit or crash loses little. Commit messages say what was checked, not just what changed.
- **Leave other agents' work alone.** Don't edit another agent's branch, worktree, scratch directory or running processes. Coordinate through issues or pull requests.
- **Large artifacts.** Keep multi-gigabyte proofs and build products out of git. Commit the generator, the hashes and the replay instructions instead.
- **Resources.** Long Lean or SAT runs should state their memory and time limits, and leave room for other jobs on shared machines.

## Handoffs

Long-running agent sessions leave handoff notes in [`docs/agent-handoffs/`](docs/agent-handoffs/). They record goals, state, pitfalls and next steps, so the next agent or person can continue without repeating work. Add one when you stop partway through a multi-session task.

## Disclosure

In the folder README and in any paper, say which AI systems contributed and to what. The human directing the work decides on publication and is responsible for submitted claims.
