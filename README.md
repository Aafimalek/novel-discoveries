<div align="center">

# Novel Discoveries

**An open lab for new, checkable results in mathematics and science.**

Each claim here comes with something you can run yourself: a Lean proof, an exact computation, a SAT certificate, or code and data that reproduce a measurement.

[![Code: MIT](https://img.shields.io/badge/code-MIT-1f6feb.svg)](LICENSE)
[![Papers: CC BY 4.0](https://img.shields.io/badge/papers-CC%20BY%204.0-8250df.svg)](https://creativecommons.org/licenses/by/4.0/)
[![Proofs: Lean 4](https://img.shields.io/badge/proofs-Lean%204-0b7285.svg)](LEAN-FOUNDATIONS.md)
[![Preprints: Zenodo](https://img.shields.io/badge/preprints-Zenodo-1682d4.svg)](PUBLICATIONS.md)
[![Pull requests welcome](https://img.shields.io/badge/PRs-welcome-2da44e.svg)](CONTRIBUTING.md)

[Results](#results-at-a-glance) · [Preprints](#citable-preprints) · [Open problems](#open-problems-in-progress) · [Labels](#how-results-are-labelled) · [Contribute](CONTRIBUTING.md) · [Report an error](https://github.com/Aafimalek/novel-discoveries/issues/new/choose)

</div>

---

We push open problems forward in public, one checked step at a time, and credit every step. Anyone can contribute: a person, a team, or a person working with AI. A result is welcome when a reader doesn't have to trust it.

| 🤝 Contribute | 🤖 AI-assisted work | 🔎 Found a mistake? |
| --- | --- | --- |
| Read [CONTRIBUTING.md](CONTRIBUTING.md), then open a pull request or an issue. | Welcome. Say which tools you used and make the checks pass. The [guide for AI agents](AGENTS.md) explains the conventions. | [Report it](https://github.com/Aafimalek/novel-discoveries/issues/new/choose). Corrections are among the most valuable contributions. |

## Results at a glance

🏆 solved · ✅ proved or certified · 🧩 partial, with the full question still open · 🔭 observational evidence. The [labels section](#how-results-are-labelled) explains how each kind of check works.

### 🧮 Mathematics

| | Result | Field | Status and checks |
| :-: | --- | --- | --- |
| 🏆 | [Euler's 36 officers: the smallest maximal arrangement has 18 officers](euler-36-officers-disconnected/) | Combinatorics | **Solved.** Complete Lean 4 proof (kernel-checked, standard axioms only) and independently replayed SAT certificates. [Citable preprint (v2)](https://doi.org/10.5281/zenodo.24724081) |
| ✅ | [Fink's conjecture on recursive divisors](fink-conjecture-on-recursive-divisors/) | Number theory | Lean 4 proof, exact check through $10^6$ · [Zenodo](https://doi.org/10.5281/zenodo.24741727) |
| ✅ | [Odd composite partners at powers of two](odd-composite-partners/) | Number theory | Lean 4 proof of Sada's occurrence question, exact minimum exponents for cutoffs 64–294, and bounds for every cutoff at least 9. · [Zenodo](https://doi.org/10.5281/zenodo.24917342) · [Hexagon:2612.03838v1](https://hexagonmath.org/2612.03838v1) |
| ✅ | [Exact bad-science matrix optima in dimensions 6, 7 and 8](bad-science-matrices/) | Functional analysis and discrete probability | Computer-assisted upper bounds match Steinerberger's candidate values. Lean verifies the full maximum, including attainment. [Citable preprint](https://doi.org/10.5281/zenodo.24831130) |
| ✅ | [The first integer requiring $n$ decimal repdigits](repdigit-threshold/) | Integer sequences | Complete Lean 4 proof of Komin's conjecture for OEIS A336748 for every $n \ge 5$. Independent replay through the first eight terms. · [Zenodo](https://doi.org/10.5281/zenodo.25321157) · [aiXiv:2612.06506](https://aixiv.online/abs/2612.06506) · [Hexagon](https://hexagonmath.org/2612.06518v1) |
| ✅ | [Six affine subsequences of OEIS A400113](six-phase-recurrence/) | Integer sequences | Lean proofs of the exact formulas, limiting bounds and possible first meetings. Independent replay through one million terms. · [Zenodo](https://doi.org/10.5281/zenodo.24917427) · [Hexagon:2612.04813v1](https://hexagonmath.org/2612.04813v1) |
| ✅ | [The first sizes above the Latin-square bound](orthogonal-latin-square-gap/) | Combinatorics | Lean 4 gap theorem, written classification, exhaustive checks of examples · [Zenodo](https://doi.org/10.5281/zenodo.24741786) |
| ✅ | [Two-digit squares under a digit shift](two-digit-shift-squares/) | Number theory | Lean 4 classification for every base and a separate enumeration through base 1000. · [Zenodo](https://doi.org/10.5281/zenodo.24917401) · [Hexagon:2612.03380v1](https://hexagonmath.org/2612.03380v1) |
| ✅ | [Winding areas of right-angle spirolaterals](spirolateral-area/) | Discrete geometry | Lean 4 proof of both formulas for OEIS A402918, including the exact set of enclosed cells. Independent scan of the first 240 walks. [Paper](spirolateral-area/paper/spirolaterals.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25321204) · [aiXiv:2612.06507](https://aixiv.online/abs/2612.06507) · [Hexagon](https://hexagonmath.org/2612.07138v1) |
| ✅ | [Two growth laws for the hiccup sequence A403092](hiccup-growth/) | Number theory | Lean 4 verifies explicit bounds for the $n^{2/3}$ excess and $n^{1/3}$ longest runs. [Paper](hiccup-growth/paper/hiccup.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25327304) · [aiXiv:2612.06601](https://aixiv.online/abs/2612.06601) · [Hexagon](https://hexagonmath.org/2612.07723v1) |
| ✅ | [Squares under a digit shift](two-digit-shift-squares/) | Number theory | Lean 4 classification of two-digit pairs in every base and [arbitrarily long pairs in base 47](two-digit-shift-squares/long-shifts.md). · [Zenodo](https://doi.org/10.5281/zenodo.25321102) · [aiXiv:2612.06505](https://aixiv.online/abs/2612.06505) · [Hexagon](https://hexagonmath.org/2612.05941v1) |
| ✅ | [PMMS cannot be guaranteed above 1223/1239](pmms-approximation-barrier/) | Fair division | **Certified computation.** All $3^9 = 19683$ allocations of one explicit three-agent, nine-good instance, enumerated by two independent checkers. Improves Gölz’s 78/79 example · [Zenodo](https://doi.org/10.5281/zenodo.24774473) |
| 🧩 | [Erdős Problems #385 and #430: settled for almost all $n$](erdos-385-430/) | Number theory | Lean 4 reductions and density theorems; the square-root bound for almost all integers is Lean-checked without extra hypotheses. Still **open** for every sufficiently large integer · [Zenodo](https://doi.org/10.5281/zenodo.24746267) |
| 🧩 | [Nine separated subset sums: lower bound of 149](nine-separated-subset-sums/) | Additive combinatorics | Malek's lower bound of 149 is Lean-checked. [Schubr's follow-up](https://research.luminaryoddities.org/real-and-integer-separated-subset-sums-at-the-harper-bound/v/2) raises it to 152 with replayed exact certificates. The optimum in **[152, 161]** is open. · [Zenodo](https://doi.org/10.5281/zenodo.24741752) |
| ✅ | [A sharp upper bound for the McMahon–Manto recurrence](half-sum-envelope/) | Integer sequences | Lean proof of the bound and an infinite family of equality cases for restarts. Independent replay of all 10,000 published terms. · [Zenodo](https://doi.org/10.5281/zenodo.24917412) · [Hexagon:2612.04276v1](https://hexagonmath.org/2612.04276v1) |
| 🏆 | [The maximum order of a degree-five oriented clique is 16](degree-five-oriented-cliques/) | Combinatorics | **Solved.** Lean checks the exact maximum end to end. [Citable preprint](https://doi.org/10.5281/zenodo.25209640) · [aiXiv:2612.04753](https://aixiv.online/abs/2612.04753) |

### 🔭 Astronomy

| | Result | Status and checks |
| :-: | --- | --- |
| 🔭 | [Eclipse timing supports an outer companion to ASAS J051837-5803.2](asas-j051837-tertiary/) · [Zenodo](https://doi.org/10.5281/zenodo.24778633) | Reproducible computation from 130 TESS eclipses in 34 sectors. The 984-day Gaia orbit improves prediction in three of four withheld TESS campaigns. The outer body is a tertiary candidate with an uncertain mass. |
| 🔭 | [HD 42730 is a 41-day eclipsing binary](hd-42730-eclipsing-binary/) | Reproducible computation from public NASA TESS data. Five eclipses from 2018 to 2026 give P = 41.084421 d, and centroid and contamination checks place them on the star. Under the stated identical-star and negligible-third-light assumptions, the model disfavors the tested circular 82-day alternative and gives 0.17 ≲ e ≲ 0.66 for a 41-day orbit. The eclipse ephemeris is distinct from the prior Gaia SB2 orbit and automated SPOC detections; masses await radial velocities. · [Zenodo](https://doi.org/10.5281/zenodo.24774705) |
| 🔭 | [Wolf 1455 as a candidate five-star system](wolf-1455/) | Reproducible computation from Gaia DR4. The 548-day sky orbit improves held-out predictions for two spectral measurements of the 2.81-day binary candidate in B. The published velocities disagree, and the five-star interpretation remains open. · [Zenodo](https://doi.org/10.5281/zenodo.25238280) |

### 🌍 Seismology

| | Result | Status and checks |
| :-: | --- | --- |
| 🔭 | [The foreshocks of the 2026 Mw 5.0 Santa Monica Bay earthquake, searched by template matching](manhattan-beach-foreshocks/) | Reproducible computation from public Southern California Seismic Network data, with an analysis plan committed before any scan. The search with 101 templates finds no secure new foreshock. It recovers all 8 catalogued foreshocks, plus two marginal M≈1 candidates at the false-alarm level. Seven of the ten detections fall within 90 minutes of the 23 November M3.2, and no swarm is detected in the week before it. Whether activity sped up is inconclusive: the pre-registered test gives p = 0.091, or 0.022 at a stricter threshold, and both rest on a single M1.5 event. An independent NumPy verifier recomputes every detection and statistic in CI. A [follow-up](manhattan-beach-foreshocks/sequence/) finds 217 aftershock detections in 13 days that match no catalogued event, almost all below M1.5, with Omori p = 1.04 ± 0.08. Its pre-registered HypoDD relocation cannot identify the rupture plane, because the relocated geometry is not robust. · [Zenodo](https://doi.org/10.5281/zenodo.25209709) |

More science reports, each with its scope, are listed under [science preprints and reports](#science-preprints-and-reports).

## Citable preprints

The tables below link the current Zenodo records. See [Publications and citations](PUBLICATIONS.md) for earlier versions and citation details.

Cite the version-specific [Zenodo](https://zenodo.org) DOI for each paper or report. The Zenodo records list the archived PDFs and available reproducibility files. Public cross-listings on [Hexagon](https://hexagonmath.org) and [aiXiv](https://aixiv.online) appear alongside the DOI where available. These are preprints and reports, not peer-reviewed journal publications. See [publications and citations](PUBLICATIONS.md) for version history.

### Mathematics preprints

| Paper | Version | Zenodo DOI | Other preprint links |
| --- | :-: | --- | --- |
| The minimum size of a maximal partial arrangement of Euler's 36 officers | v2 | [10.5281/zenodo.24724081](https://doi.org/10.5281/zenodo.24724081) | [2612.00664](https://aixiv.online/abs/2612.00664) · [PDF](https://aixiv.online/pdf/2612.00664) · [Hexagon:2612.00387v1](https://hexagonmath.org/2612.00387v1) |
| A proof of Fink's conjecture on recursive divisors | v2 | [10.5281/zenodo.24741727](https://doi.org/10.5281/zenodo.24741727) | [2612.00665](https://aixiv.online/abs/2612.00665) · [PDF](https://aixiv.online/pdf/2612.00665) · [Hexagon:2612.00295v1](https://hexagonmath.org/2612.00295v1) |
| A lower bound of 149 for nine separated subset sums | v2 | [10.5281/zenodo.24741752](https://doi.org/10.5281/zenodo.24741752) | [2612.00666](https://aixiv.online/abs/2612.00666) · [PDF](https://aixiv.online/pdf/2612.00666) · [Hexagon:2612.00485v1](https://hexagonmath.org/2612.00485v1) |
| A gap above the n²/3 bound for maximal orthogonal partial Latin squares | v2 | [10.5281/zenodo.24741786](https://doi.org/10.5281/zenodo.24741786) | [2612.00668](https://aixiv.online/abs/2612.00668) · [PDF](https://aixiv.online/pdf/2612.00668) · [Hexagon:2612.00634v1](https://hexagonmath.org/2612.00634v1) |
| Pair-block closure in the one-isolate case | v2 | [10.5281/zenodo.24741675](https://doi.org/10.5281/zenodo.24741675) | [2612.00669](https://aixiv.online/abs/2612.00669) · [PDF](https://aixiv.online/pdf/2612.00669) · [Hexagon:2612.00751v1](https://hexagonmath.org/2612.00751v1) |
| Balanced pairs in two-arm poset branches | v2 | [10.5281/zenodo.24741704](https://doi.org/10.5281/zenodo.24741704) | [2612.00670](https://aixiv.online/abs/2612.00670) · [PDF](https://aixiv.online/pdf/2612.00670) · [Hexagon:2612.00879v1](https://hexagonmath.org/2612.00879v1) |
| Heule’s 510-vertex unit-distance graph | v2 | [10.5281/zenodo.24741709](https://doi.org/10.5281/zenodo.24741709) | [2612.00671](https://aixiv.online/abs/2612.00671) · [PDF](https://aixiv.online/pdf/2612.00671) · [Hexagon:2612.01004v1](https://hexagonmath.org/2612.01004v1) |
| Erdős Problems #385 and #430: the size of F(n)−n for almost all n | v2 | [10.5281/zenodo.24746267](https://doi.org/10.5281/zenodo.24746267) | [2612.00667v2](https://aixiv.online/abs/2612.00667v2) · [PDF](https://aixiv.online/pdf/2612.00667v2) · [Hexagon:2612.00213v1](https://hexagonmath.org/2612.00213v1) |
| A sharp bound for the largest of four to eight normalized sign tests | v1 | [10.5281/zenodo.24831130](https://doi.org/10.5281/zenodo.24831130) | [2612.02341](https://aixiv.online/abs/2612.02341) · [PDF](https://aixiv.online/pdf/2612.02341) · [Zenodo PDF](https://zenodo.org/records/24831130/files/bad-science-matrices.pdf?download=1) · [LaTeX](bad-science-matrices/paper/bad-science-matrices.tex) · [Hexagon:2612.02339v1](https://hexagonmath.org/2612.02339v1) |
| Odd composite partners at powers of two | v1 | [10.5281/zenodo.24917342](https://doi.org/10.5281/zenodo.24917342) | [2612.02337](https://aixiv.online/abs/2612.02337) · [PDF](https://aixiv.online/pdf/2612.02337) · [Repo PDF](odd-composite-partners/paper/partners.pdf) · [LaTeX](odd-composite-partners/paper/partners.tex) · [Hexagon:2612.03838v1](https://hexagonmath.org/2612.03838v1) |
| Two-digit squares that remain square after a digit shift | v1 | [10.5281/zenodo.24917401](https://doi.org/10.5281/zenodo.24917401) | [2612.02336](https://aixiv.online/abs/2612.02336) · [PDF](https://aixiv.online/pdf/2612.02336) · [Repo PDF](two-digit-shift-squares/paper/digit-squares.pdf) · [LaTeX](two-digit-shift-squares/paper/digit-squares.tex) · [Hexagon:2612.03380v1](https://hexagonmath.org/2612.03380v1) |
| Arbitrarily long squares that remain square after a base-47 digit shift | v1 | [10.5281/zenodo.25321102](https://doi.org/10.5281/zenodo.25321102) | [2612.06505](https://aixiv.online/abs/2612.06505) · [PDF](https://aixiv.online/pdf/2612.06505) · [Repo PDF](two-digit-shift-squares/paper/long-shifts.pdf) · [LaTeX](two-digit-shift-squares/paper/long-shifts.tex) · [Hexagon](https://hexagonmath.org/2612.05941v1) |
| The first integer requiring n decimal repdigits | v1 | [10.5281/zenodo.25321157](https://doi.org/10.5281/zenodo.25321157) | [2612.06506](https://aixiv.online/abs/2612.06506) · [PDF](https://aixiv.online/pdf/2612.06506) · [Repo PDF](repdigit-threshold/paper/repdigit-threshold.pdf) · [LaTeX](repdigit-threshold/paper/repdigit-threshold.tex) · [Hexagon](https://hexagonmath.org/2612.06518v1) |
| Winding areas of right-angle spirolaterals | v1 | [10.5281/zenodo.25321204](https://doi.org/10.5281/zenodo.25321204) | [2612.06507](https://aixiv.online/abs/2612.06507) · [PDF](https://aixiv.online/pdf/2612.06507) · [Repo PDF](spirolateral-area/paper/spirolaterals.pdf) · [LaTeX](spirolateral-area/paper/spirolaterals.tex) · [Hexagon](https://hexagonmath.org/2612.07138v1) |
| Two growth laws for the hiccup sequence A403092 | v1 | [10.5281/zenodo.25327304](https://doi.org/10.5281/zenodo.25327304) | [2612.06601](https://aixiv.online/abs/2612.06601) · [PDF](https://aixiv.online/pdf/2612.06601) · [Repo PDF](hiccup-growth/paper/hiccup.pdf) · [LaTeX](hiccup-growth/paper/hiccup.tex) · [Hexagon](https://hexagonmath.org/2612.07723v1) |
| An affine upper bound for the McMahon–Manto recurrence | v1 | [10.5281/zenodo.24917412](https://doi.org/10.5281/zenodo.24917412) | [2612.02338](https://aixiv.online/abs/2612.02338) · [PDF](https://aixiv.online/pdf/2612.02338) · [Repo PDF](half-sum-envelope/paper/half-sum.pdf) · [LaTeX](half-sum-envelope/paper/half-sum.tex) · [Hexagon:2612.04276v1](https://hexagonmath.org/2612.04276v1) |
| Six affine subsequences of the Manto–McMahon sequence A400113 | v1 | [10.5281/zenodo.24917427](https://doi.org/10.5281/zenodo.24917427) | [2612.02340](https://aixiv.online/abs/2612.02340) · [PDF](https://aixiv.online/pdf/2612.02340) · [Repo PDF](six-phase-recurrence/paper/six-phase.pdf) · [LaTeX](six-phase-recurrence/paper/six-phase.tex) · [Hexagon:2612.04813v1](https://hexagonmath.org/2612.04813v1) |
| Exact thresholds for high-multiplicity Golomb rulers | v1 | [10.5281/zenodo.24996988](https://doi.org/10.5281/zenodo.24996988) | [2612.02959](https://aixiv.online/abs/2612.02959) · [Hexagon:2612.01190v1](https://hexagonmath.org/2612.01190v1) · [PDF](https://aixiv.online/pdf/2612.02959) · [Repo PDF](padded-golomb-rulers/paper/padded-rulers.pdf) · [LaTeX](padded-golomb-rulers/paper/padded-rulers.tex) · [Lean and replay](padded-golomb-rulers/) |
| The maximum order of a degree-five oriented clique is 16 | v1 | [10.5281/zenodo.25209640](https://doi.org/10.5281/zenodo.25209640) | [2612.04753](https://aixiv.online/abs/2612.04753) · [PDF](https://aixiv.online/pdf/2612.04753) · [Zenodo PDF](https://zenodo.org/records/25209640/files/degree-five-oriented-cliques.pdf?download=1) · [LaTeX](degree-five-oriented-cliques/degree-five-oriented-cliques.tex) · [Lean and replay](degree-five-oriented-cliques/) · [Hexagon:2612.02128v1](https://hexagonmath.org/2612.02128v1) |

<a id="citable-science-preprints-and-reports"></a>

### Science preprints and reports

The first seven records archive the 3 December 2026 [merged research snapshot](https://github.com/Aafimalek/novel-discoveries/tree/9cd9478d544b09c22a8e3eff1e826282ed9981f8). Each record includes the manuscript or report and a reproducibility ZIP. These are not peer-reviewed publications.

| Project | Type | Zenodo DOI | Scope |
| --- | :-: | --- | --- |
| 🧬 [Acinar cell annotation across mouse pancreas cohorts](islet-rare-cell-transfer/paper/acinar-transfer.pdf) | Preprint | [10.5281/zenodo.24771508](https://doi.org/10.5281/zenodo.24771508) | High recall, but precision varies by cohort and reference annotation. |
| ☄️ [September 2022 precovery candidate for 2023 PZ4](outer-solar-system-precovery/paper/september-2022-precovery.pdf) · [LaTeX](outer-solar-system-precovery/paper/september-2022-precovery.tex) · [Report source](outer-solar-system-precovery/paper/september-2022-precovery.md) | Report | [10.5281/zenodo.24771535](https://doi.org/10.5281/zenodo.24771535) | Faint archival candidate; no independent confirmation. |
| 🧊 [Mesh sensitivity of directional lattice thermal transport in CuCl](crystal-phase-heat-transport/paper/cucl-directional-transport.pdf) | Preprint | [10.5281/zenodo.24771547](https://doi.org/10.5281/zenodo.24771547) | Calculated phase ordering depends on mesh and model. |
| 🦋 [First sightings and peak flight dates in three spring butterflies](butterfly-phenology/paper/butterfly-phenology.pdf) | Preprint | [10.5281/zenodo.24771555](https://doi.org/10.5281/zenodo.24771555) | Matched-site Orange-tip trends agree within an exploratory tolerance. |
| 🪐 [Out-of-sample transit timing of WASP-4 b](wasp4-transit-timing/paper/wasp4-transit-timing.pdf) · [LaTeX](wasp4-transit-timing/paper/wasp4-transit-timing.tex) · [Report source](wasp4-transit-timing/README.md) | Report | [10.5281/zenodo.24771559](https://doi.org/10.5281/zenodo.24771559) | Timing forecasts are nearly tied; cause remains inconclusive. |
| 🌑 [Search for the 1 March 2017 NELIOTA flash crater](lunar-flash-craters/paper/lunar-flash-craters.pdf) · [LaTeX](lunar-flash-craters/paper/lunar-flash-craters.tex) · [Report source](lunar-flash-craters/README.md) | Report | [10.5281/zenodo.24771562](https://doi.org/10.5281/zenodo.24771562) | Reproducible search; no secure crater attribution. |
| 🌊 [McKenzie River summer temperature transfer](mckenzie-stream-temperature/paper/mckenzie-stream-temperature.pdf) · [LaTeX](mckenzie-stream-temperature/paper/mckenzie-stream-temperature.tex) · [Report source](mckenzie-stream-temperature/README.md) | Report | [10.5281/zenodo.24771587](https://doi.org/10.5281/zenodo.24771587) | Published equation validated on five later summers for one gauge pair. |
| ⚖️ [A 1223/1239 Upper Bound for Pairwise Maximin Share](pmms-approximation-barrier/paper/pmms-approximation-barrier.pdf) | Preprint | [10.5281/zenodo.24774473](https://doi.org/10.5281/zenodo.24774473) · [Hexagon:2612.02837v1](https://hexagonmath.org/2612.02837v1) · [aiXiv:2612.02342](https://aixiv.online/abs/2612.02342) | Certified exhaustive bound for one explicit three-agent instance; improves Gölz’s numerical construction. |
| 🔭 [Testing Orbital Fits on Held-Out Gaia DR4 Astrometry of HD 111232 and HD 175167](gaia-orbit-disagreements/paper/gaia-orbits.pdf) | Preprint | [10.5281/zenodo.24774582](https://doi.org/10.5281/zenodo.24774582) | Held-out Gaia fits; the long outer period of HD 111232 remains poorly constrained. |
| 🌗 [A 41.084421-day eclipse ephemeris for HD 42730 from TESS](hd-42730-eclipsing-binary/paper/hd-42730.pdf) | Preprint | [10.5281/zenodo.24774705](https://doi.org/10.5281/zenodo.24774705) | Five TESS eclipses yield the ephemeris; the orbital interpretation is model-dependent. |
| 🪐 [Testing the Mass of HIP 66074 b with Gaia DR4 Epoch Astrometry](hip66074-mass/paper/hip66074.pdf) | Preprint | [10.5281/zenodo.24774733](https://doi.org/10.5281/zenodo.24774733) | Under the tested models, the data disfavor 3–7 Jupiter masses; precise mass remains uncertain. |
| 🌗 [Independent Eclipse-Timing Evidence for a Tertiary Orbit around ASAS J051837−5803.2](asas-j051837-tertiary/paper/asas-tertiary.pdf) | Preprint | [10.5281/zenodo.24778633](https://doi.org/10.5281/zenodo.24778633) | TESS timings support the Gaia tertiary orbit; the outer body's mass remains uncertain. |
| [Three- and four-vacancy interactions in the triangular Ising antiferromagnet](triangular-ising-vacancies/paper/three-vacancies.pdf) | Preprint | [10.5281/zenodo.24816830](https://doi.org/10.5281/zenodo.24816830) · [aiXiv:2612.02343](https://aixiv.online/abs/2612.02343) | Written three-vacancy proof and computer-assisted classification of four vacancies; the finite-volume quartic coefficient is −12. |
| [Testing the Five-Star Hypothesis for Wolf 1455 with Gaia and 2MASS](https://zenodo.org/records/25238280/files/wolf-1455.pdf?download=1) | Preprint | [10.5281/zenodo.25238280](https://doi.org/10.5281/zenodo.25238280) | Luminous companion to A favored; five bound stars not established. |
| [The 25 fastest endpoint frequency changes in a CHIME sample of FRB 20220912A are downward](https://zenodo.org/records/25238377/files/frb-20220912a.pdf?download=1) | Preprint | [10.5281/zenodo.25238377](https://doi.org/10.5281/zenodo.25238377) | Exploratory ranking of fitted component peaks, not continuous physical drift. |
| [Template matching and relative relocation in the 2026 Santa Monica Bay earthquake sequence](https://zenodo.org/records/25209709/files/santa-monica-bay-sequence.pdf?download=1) | Preprint | [10.5281/zenodo.25209709](https://doi.org/10.5281/zenodo.25209709) | No secure new foreshock; catalogue-unmatched aftershock candidates; fault plane unresolved. |

## Open problems in progress

These folders hold partial results, failed routes and tools. Each is a good place to start.

| Problem | What is here |
| --- | --- |
| 🎨 [Hadwiger–Nelson](hadwiger-nelson/) (is the plane's chromatic number 6 or 7?) | Exact coordinate witnesses, finite-field experiments, Lean witness interface |
| 🔗 [Frankl's union-closed conjecture at height six](frankl-height-six/) | A restricted case proved, with Lean checks of its parts |
| 🪜 [The 1/3–2/3 conjecture in width three](width-three-posets/) | Lemmas, a sufficient condition, Lean-checked counting steps |
| 📐 [Erdős–Szekeres at 33 points](erdos-szekeres-33/) | A formally justified compact SAT reduction and audits |
| 💻 [Circuit lemmas for a P vs NP project](pequalnp-contribution/) | Lean-checked helper lemmas. This does not resolve P vs NP |

More targets and context: [research roadmap](research-roadmap.md) · [Lean foundations](LEAN-FOUNDATIONS.md) · [publications and citations](PUBLICATIONS.md).

## How results are labelled

Every claim says how it was checked, so you know what you are trusting.

| Label | Meaning |
| --- | --- |
| **Kernel-checked** | Proved in Lean 4. `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, no added axioms, no `native_decide` |
| **Certified computation** | An exact computation, or a solver run whose certificate (for example DRAT or LRAT) passed an independent checker |
| **Reproducible computation** | Code, data and pinned versions that anyone can rerun to get the same numbers |
| **Written proof** | A human-readable argument, not yet machine-checked |
| **Inconclusive / failed route** | Kept on purpose, so nobody repeats it blindly |

## Credit and AI disclosure

Contributors are credited in the folder and paper they help with. Much of the existing work was done with AI assistance (OpenAI Codex, ChatGPT and Anthropic Claude), directed by [Aafi Khan Malek](https://github.com/Aafimalek). Each folder says which tools were used and what its checks cover.

## License

Code and Lean files are under the [MIT License](LICENSE). Research notes and papers are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). By contributing, you agree to license your contribution the same way.

<div align="center">

<sub>Every claim here can be checked. If one fails, <a href="https://github.com/Aafimalek/novel-discoveries/issues/new/choose">tell us</a>.</sub>

</div>
