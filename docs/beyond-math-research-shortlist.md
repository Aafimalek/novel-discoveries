# Five verifiable research problems beyond mathematics

Shortlist prepared on 2 December 2026 for Novel Discoveries. Each target has a public starting point, a bounded contribution, and a way for another person to check it. The ranking favors a clear finish line and a useful first result. All five are research candidates. The checks below describe future work.

| Rank | Problem | First contribution | Evidence for completion |
| --- | --- | --- | --- |
| 1 | Improve the 100 nm RGB metalens | Reproduce the published design and build a checker for Shoal | A valid design beats the reference in converged optical simulations |
| 2 | Restore LLVM's missed sign-mask optimization | Reproduce the issue and isolate the pass interaction | A patch passes LLVM regression tests and Alive2 refinement checks |
| 3 | Improve cell-type annotation across experimental batches | Reproduce the Open Problems logistic-regression baseline | A method improves rare-label performance on frozen and independent held-out splits |
| 4 | Find a missing archival observation of a trans-Neptunian object | Replay known precovery detections and inventory earlier exposures for named targets | An uncataloged observation is independently measured from the original images |
| 5 | Find a missing 1845 newspaper reprint of *The Raven* | Recover a known printing from digitized newspapers as a positive control | A dated page scan establishes a reprint absent from the checked bibliographies |

## 1. Improve the 100 nm RGB metalens

**Photonics · Published benchmark.** Can we design a 10 µm binary metalens that focuses 450, 550, and 650 nm light at the prescribed point, keeps its minimum feature width and gap at 100 nm, and improves the weakest color? Shoal lists an open task with a reported baseline of 18.8005 and zero scored routes. Its Rules page says the project currently declares no automated checks. The archived invrs leaderboard provides both the reference geometry and its recorded score, 18.800529420963034. [Shoal rules](https://shoal.club/shoal/invrs-rgb-metalens/rules) · [Pinned reference results](https://github.com/invrs-io/leaderboard/blob/ed27c5c872940658e637ef37b6554e01785bd04c/challenges/metalens/leaderboard.txt) · [Reference geometry](https://github.com/invrs-io/leaderboard/blob/ed27c5c872940658e637ef37b6554e01785bd04c/challenges/metalens/solutions/240709_mfschubert_2b839ac48f77ac3fa9730c66ffed1f325833df4544a1b5f11beda392a0ad7438.csv)

**First contribution.** Build a command that checks the challenge dimensions and binary mask, measures width and spacing using the benchmark's geometry rules, and scores all three wavelengths with pinned invrs-gym and FMMAX versions. Run it on the published valid design and an intentionally invalid design with sub-100 nm spacing. The verifier is useful to Shoal even before there is an improved lens. [Official simulation and length-scale example](https://invrs-io.github.io/leaderboard/notebooks/challenges/metalens.html) · [Pinned simulator source](https://github.com/invrs-io/gym/tree/e4f4f9c9ce9de287fbe54618c8e6cce7681bc87e)

**Finish line.** Release a geometry and a one-command replay. Re-score both designs under identical settings, then refine the numerical resolution until the improvement exceeds the observed convergence variation. Seek a separate electromagnetic solver for confirmation. This establishes an improved simulated design under the stated benchmark conditions. A GPU may help with the search.

## 2. Restore LLVM's missed sign-mask optimization

**Compiler engineering · Open upstream issue.** LLVM issue #247082 gives an equivalent form of an existing regression input that retains shift, mask and addition instructions after optimization. The target is to recover the sign test that selects 7 or 0 and to identify which equivalent forms share the same missed optimization. GitHub listed the issue as open and unassigned during review, with no linked patch found. [LLVM issue and reproduction](https://github.com/llvm/llvm-project/issues/247082)

**First contribution.** Reproduce the report on the issue's LLVM commit and on current main. Compare the pass traces for the original addition and the subtraction-of-negation form. Add small regression inputs that isolate which changes to bit width, mask or use count preserve the opportunity. Use the source and optimized IR as inputs to Alive2. [Existing LLVM regression test](https://github.com/llvm/llvm-project/blob/76162fb68264a68f93c53b5df12beea989c8d43b/llvm/test/Transforms/InstCombine/add-mask.ll) · [Alive2](https://github.com/AliveToolkit/alive2)

**Finish line.** The patched compiler reduces the reported input under InstCombine and the O2 pipeline, preserves the other required behavior in positive and negative regression cases, and passes the relevant LLVM test suite. Alive2 must prove refinement for each claimed IR pair under its specified bit widths and flags. Record the covered cases and upstream review status. This has the closest verification workflow to our Lean work.

## 3. Improve cell-type annotation across experimental batches

**Single-cell data analysis · Open Problems Label Projection v2.0.0.** Can a CPU-friendly classifier improve recognition of rare annotated cell types in a held-out experimental batch? Start with the Mouse Pancreatic Islet Atlas. The released task provides reference and test splits, four metrics, and a logistic-regression baseline. The benchmark page also flags missing results for this dataset, so reproducing the evaluation with a complete score record has standalone value. [Open Problems benchmark v2.0.0](https://openproblems.bio/benchmarks/label_projection/?version=v2.0.0) · [Versioned task and scorer](https://github.com/openproblems-bio/task_label_projection/releases/tag/v2.0.0) · [Benchmark paper](https://doi.org/10.1038/s41587-025-02694-w)

**First contribution.** Replay the official logistic-regression component on the released mouse atlas split. Save predictions, the four official metrics and per-label support. Test whether training-only class weighting improves the rare labels. Freeze the definition of rarity, the scoring rule, and model selection before examining the test labels. Where the atlas metadata permit, repeat on complete held-out studies with common labels and keep cells from the same biological sample together. [Mouse atlas and benchmark inputs](https://openproblems.bio/benchmarks/label_projection/?version=v2.0.0) · [Shoal task and split notes](https://shoal.club/shoal/openproblems-label-projection)

**Finish line.** Recompute scores from saved predictions using the official evaluator. For a claimed improvement, require a positive paired rare-label macro-F1 gain with a sample- or study-level uncertainty interval above zero, and report the overall macro-F1 change and coverage. An underpowered split can establish a reproducible benchmark audit. The scientific conclusion concerns agreement with the atlas labels.

## 4. Find a missing archival observation of a trans-Neptunian object

**Observational astronomy · Candidate precovery search.** Can we extend the recorded observation arc of one known object using a public image taken before its earliest cataloged observation? The JPL query returned 2025 FU12, 2024 PP38, 2025 DZ48, 2024 PL17 and 2023 RN167 with arcs over a year. Use these as a fixed pilot cohort and select targets with usable archive coverage. The published 2017 OF201 detections give a positive control for the method. [JPL catalog query](https://ssd-api.jpl.nasa.gov/sbdb_query.api?fields=pdes,first_obs,last_obs,data_arc,n_obs_used,H,condition_code&sb-class=TNO) · [2017 OF201 discovery paper](https://arxiv.org/abs/2505.15806)

**First contribution.** Re-measure documented 2017 OF201 exposures using two separate frames. Then snapshot the target catalog records and search public DECam and CFHT single-epoch exposures before each target's earliest Minor Planet Center observation. Record searched exposure IDs, dates, image depth and positional uncertainty. Recovering sources on known frames and testing displaced positions helps measure sensitivity and false matches. [CADC Solar System Object Image Search](https://www3.cadc-ccda.hia-iha.nrc-cnrc.gc.ca/en/ssois/documentation.html) · [NOIRLab Astro Data Archive](https://astroarchive.noirlab.edu/) · [MPC observation lookup](https://docs.minorplanetcenter.net/tutorials/notebooks/mpc_tutorial_api_observations/)

**Finish line.** Release two or more consistent new measurements from separate exposures of one object, their FITS identifiers and checksums, the no-duplicate catalog comparison, and an orbit fit with and without the new points. Verify the motion and residuals against independent astrometry and report the change in arc length. Catalog acceptance is a separate confirmation by the Minor Planet Center. The pilot still yields a useful coverage report if the relevant sky has no usable exposures.

## 5. Find a missing 1845 newspaper reprint of *The Raven*

**Bibliography · Bounded archival search.** Does the digitized U.S. newspaper corpus contain a printing between 29 January and 30 April 1845 that the Edgar Allan Poe Society's printing history and Mabbott's edition omit? The Society records early reprints and textual families, and the Library of Congress identifies the 4 February *New-York Daily Tribune* reprint. A new witness could extend the documented circulation or clarify which text a newspaper copied. [Poe Society printing history](https://eapoe.org/WORKS/info/pp073.htm) · [Mabbott edition](https://www.eapoe.org/works/mabbott/tom1p084.htm) · [Library of Congress account](https://blogs.loc.gov/catbird/2015/01/edgar-allan-poe-and-the-raven/)

**First contribution.** Freeze the dated page inventory from Chronicling America and use fuzzy matching of distinctive passages to recover known reprints before looking for new ones. Use the *Tribune* as a positive control where its scan and OCR can be fetched, and cross-check control availability with the holding library. The direct Library of Congress page returned HTTP 403 to the automated request used for this shortlist. The collection publishes bulk OCR with stable page identifiers. [Chronicling America data and page mapping](https://www.loc.gov/collections/chronicling-america/datasets/) · [Viral Texts reprint search](https://clusters.viraltexts.org/about)

**Finish line.** An independent reader can open the page scan, verify the newspaper, date, edition and column, and read enough of the poem to identify the witness. Release the stable page ID, crop coordinates, a diplomatic transcription, a comparison with known versions and the bibliography search. Claims of novelty are relative to the sources searched. A null result covers the pinned digitized corpus and documented search sensitivity.

## What the suggested sites offered

- **OpenScience.ai** publishes computational research and exposes run provenance. Its preregistration, falsification criteria and content-addressed evidence are a model for recording the empirical work above. [Platform and methodology](https://openscience.ai/)
- **MarketSplash** helped identify collaboration models. It reviews who chooses tasks and how humans and agents check contributions. [Platform roundup](https://marketsplash.com/best-platforms-people-ai-agents-open-problems/)
- **Delegate Rooms** groups collaborators around a research goal. The public science page currently highlights Lean-checked math rooms. The full room index showed a loading screen in the public view used here. [Delegate Rooms for Math and Science](https://dlgt.io/rooms/science)
- **Open Problems** provides task definitions, public data and scoring workflows. Label Projection is the direct source for item 3. [Benchmark catalog](https://openproblems.bio/benchmarks/)
- **Shoal** surfaced the most actionable cross-field lead. Its metalens challenge has an open contribution for both a verifier and a better design. [Shoal benchmarks](https://shoal.club/benchmarks)

For each eventual result, record the versions, seeds, input and output SHA-256 hashes, exact replay command, and what the verification established. **Start with the metalens verifier.** It gives us a tangible contribution before we attempt to improve the design.

OpenAI Codex researched the sources, scoped the five targets and drafted this shortlist.
