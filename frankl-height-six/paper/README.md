# Pair-block closure in the one-isolate case

[Preprint PDF](one-isolate-block-closure.pdf) · [LaTeX source](one-isolate-block-closure.tex) · [Markdown text](one-isolate-block-closure.md)

Let a nonempty finite union-closed family of nonempty sets have inclusion-chain height at most six and no point occurring in strictly more than half the members. Minimize the cardinality of its ground among all families over the same ambient type satisfying those hypotheses. If the proper-forcing graph has exactly one isolated point and at least one edge, then it has at least fourteen sources. The graph has an edge from a point to each distinct point that occurs in every member containing it.

## Kernel-checked statement

The historical Lean source, exact axiom output, and full local import closure are pinned to Git commit `e2ee55d790778fe261480552c915b08ca0701bab`. The toolchain is Lean v4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The Lake dependency lock is supplied by the repository's Lean project. [Lean theorem](../lean/FranklExcludeThirteenStars.lean) · [Axiom transcript](../logs/FranklExcludeThirteenStars.log) · [Source SHA-256](one-isolate-lean-source-sha256.txt) · [Lake lock](../../orthogonal-latin-square-gap/lean/lake-manifest.json)

```lean
theorem one_isolate_nonzero_sources_ge_fourteen {G : Finset (Finset α)}
    (hG : NoStrictMajority G) (hmin : WeakMinimalGround G)
    (hI : (isolated G).card = 1) (hk : 0 < (sources G).card) :
    14 ≤ (sources G).card
```

The declaration is in namespace `FranklForcingFiber` with `{α : Type*} [DecidableEq α]`. The fresh Windows build on 1 December 2026 compiled all 37 modules with `-j1 -M2450 -DwarningAsError=true` and exited successfully. The final theorem and the thirteen-source exclusion each report exactly `propext`, `Classical.choice`, and `Quot.sound`. An independent receipt check compared all staged source hashes, counted 37 fresh compiled modules, and checked all 123 axiom reports against the standard axiom list. [Fresh build and axiom audit](one-isolate-strict-v436.log)

## Structural lemmas used in the manuscript

| Step | Checked declarations |
| --- | --- |
| At least nine sources, and no star with several leaves | `one_isolate_nonzero_sources_ge_nine` and `multileaf_center_four_isolated`. [Small sources](../lean/FranklOneIsolateSmallSources.lean) · [Multiple leaves](../lean/FranklWitnessMultiLeaf.lean) |
| Pair exchange and the pair design | `cross_pair_top_exchange` and `starBlocks_pairDesign`. [Pair exchange](../lean/FranklTerminalPairGeometry.lean) · [Pair design](../lean/FranklOmittedStarBlocks.lean) |
| Lower and upper bounds in (1) | `leaf_pair_count_with_blocks` and `cross_pair_actual_upper_of_omitted`. [Lower bound](../lean/FranklBlockWitnesses.lean) · [Upper bound](../lean/FranklOmittedStarBlocks.lean) |
| Closure along link edges | `compressed_pair_signatures_eq_of_blockLink` and `pair_fiber_card_le_pow_block_signatures`. [Closure](../lean/FranklBlockClosureEncoding.lean) |

## Replays

Run the archive and two independent exact arithmetic checks from the repository root with Python 3.10 or later. The arithmetic programs cover the numeric inequalities and graph component bounds in the written proof. The structural implications are proved in the Lean modules.

```sh
python3 -B frankl-height-six/paper/replay-one-isolate.py
python3 -B frankl-height-six/paper/check-block-arithmetic.py
python3 -B frankl-height-six/paper/check-block-arithmetic-independent.py
```

For a clean serial rebuild, start from the repository root and use the pinned Lake environment with Mathlib's compiled dependencies available. Choose a fresh scratch directory. The script checks both toolchain revisions, stages the hashed Lean sources, compiles one module at a time with `-j1 -M2450 -DwarningAsError=true`, then checks the two final axiom lines.

The strict replay used `--stage-unused-binder-fix`. After verifying the archive, this option renames the unused hypothesis binder `hp` to `_hp` in the staged `unique_source_all_nonisolates_present` declaration in `FranklFewIsolates`. The proposition and written proof body are unchanged. The staged module has SHA-256 `48a0d17198e67d0a5b3a8dcf7a293b6e83ccc87d59f1c105945866f6ed997d2f`. The other 36 staged modules match the archived source hashes. [Static staging check](strict-preparation.log)

```sh
repo=$(pwd)
cd "$repo/orthogonal-latin-square-gap/lean"
lake env python3 -B "$repo/frankl-height-six/paper/replay-one-isolate.py" \
  --build-dir /var/tmp/codex-frankl/one-isolate-clean \
  --mathlib "$PWD/.lake/packages/mathlib" \
  --stage-unused-binder-fix
```

The Windows replay uses the working copy with the cached Mathlib project as its current directory and the separate research worktree as its source. From the cached project's `orthogonal-latin-square-gap/lean` directory, set `$franklWorktree` to the research checkout root and run the following PowerShell. Choose a fresh scratch directory if replaying twice.

```powershell
$replay = Join-Path $franklWorktree "frankl-height-six\paper\replay-one-isolate.py"
$scratch = "\\wsl.localhost\Ubuntu\var\tmp\codex-frankl\one-isolate-strict-v436"
$mathlib = Join-Path $PWD ".lake\packages\mathlib"
lake env python -X utf8 -B $replay --build-dir $scratch --mathlib $mathlib --stage-unused-binder-fix --windows-free-kb 2500000 2>&1 |
    Tee-Object -FilePath "$scratch.log"
```

To typeset the manuscript, use Tectonic 0.17.0+20260731 with `default_bundle_v33.tar`, bundle cache ID `6ffe055852f8faf66c0acbe1a7fb27f87b869a90bad1204f3bf4d9683f597c7c`. Source and output hashes and the recorded build are listed here. The PDF build is separate from the theorem replay. [Artifact SHA-256](SHA256SUMS) · [Revision replay log](preprint-replay.log)

```sh
cd frankl-height-six/paper
SOURCE_DATE_EPOCH=1796083200 tectonic one-isolate-block-closure.tex
```
