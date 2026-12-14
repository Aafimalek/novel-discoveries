# Plan addendum: aftershock scan and double-difference relocation

This addendum was written on 14 December 2026, before any aftershock waveform was scanned, any phase pick at the wider network was downloaded, or any event was relocated. It extends the foreshock study in the parent folder and leaves those results unchanged. Frozen settings are in [`config_seq.py`](config_seq.py). Changes made after this commit are listed under "Deviations".

**Already seen before writing this.**

- In the first foreshock scan, the 28 November candidate list had 2,317 rows, most of them after the mainshock. I inspected the pre-mainshock ones.
- ComCat lists 233 events within 10 km since the mainshock.
- News reports say the aftershocks cluster near the Palos Verdes fault zone.
- No aftershock locations, depths or waveforms had been examined or plotted.

## Part A: Template-matching aftershock scan

- **Window A.** From 1 h after the mainshock, 2026-11-28 18:30:29.73 UTC, to 2026-12-12 00:00:00 UTC (13.23 days). The first hour is excluded, because coda and overlapping events make template matching unreliable there. The same rule excluded first-hour events as templates.
- **Detector.** Unchanged from the parent study:
  - the same 101 templates, the same 8 stations and BH channels;
  - 2–8 Hz, a 20 sample/s absolute grid, at least 8 valid channels;
  - threshold 9 × MAD per template and UTC day, 2 s association, magnitude from the median amplitude ratio;
  - the same day-edge handling.

  The raw days go in `sequence/cache/`, so the parent pipeline never reads them.
- **Catalogue.** A new ComCat snapshot within 10 km of the mainshock, 1 November – 14 December 2026, saved as `sequence/data/comcat_sequence.csv`. The parent snapshot is not touched. The comparison volume is the parent one: 3 km, 8–20 km depth, `ci` events.

**Outcomes:**

1. Detections in A, against catalogued events in the volume and time-reversed detections in A.
2. Leave-one-out recall. A catalogued event in A counts as recovered when a template other than its own exceeds 9 × MAD within 2 s of it.
3. Completeness over time. Counts and median magnitudes of detections and catalogued events in four bins: 1–6 h, 6–24 h, 1–3 days and 3–13.2 days after the mainshock.
4. Magnitude–frequency. Mc is the maximum-curvature magnitude plus 0.2, computed separately for detections and for catalogued events in A. The b-value is the Aki maximum-likelihood estimate for continuous magnitudes above Mc, with the Shi–Bolt standard error.
5. Omori–Utsu decay. K/(t+c)^p is fitted by maximum likelihood to detections with M ≥ Mc in A, with t measured from the mainshock and the fit starting at 1 h. Standard errors come from the numerical Hessian. The same fit is repeated for catalogued events with M ≥ their Mc.
6. Clipping check. For the templates of M ≥ 3.5, the largest absolute raw count in each template window is reported. Windows above 7.5 × 10⁶ counts are flagged, which is 90% of 24-bit full scale.

## Part B: Double-difference relocation

- **Events.** Catalogued events only: ComCat `ci` events within 6 km epicentral distance of the mainshock, at 5–25 km depth, from 2026-11-20 to 2026-12-12 00:00 UTC. This includes the mainshock and the foreshocks. Detections from Part A are not relocated.
- **Picks.** The SCEDC QuakeML preferred-origin arrivals with time weight above 0, at CI stations within 100 km epicentral distance. Station coordinates come from the SCEDC station service.
- **Catalogue differential times.** These come from `ph2dt` (HypoDD, commit `fb40407`), with:
  - MINWGHT 0, MAXDIST 100 km, MAXSEP 3 km, MAXNGH 20;
  - MINLNK 8, MINOBS 8, MAXOBS 60.
- **Cross-correlation differential times.**
  - **Data.** 100 sample/s HH channels at CI stations within 60 km, from origin − 5 s to origin + 35 s, bandpassed at 1.5–15 Hz (4-pole, zero-phase).
  - **Pairs and phases.** Only event pairs linked in `dt.ct`, at stations where both events have a pick of the phase.
  - **Windows.** P on HHZ from 0.2 s before to 1.0 s after the pick. S on HHN and HHE from 0.2 s before to 1.4 s after the pick, keeping the component with the higher correlation.
  - **Lags.** The lag search is limited to ±0.25 s and refined to a sub-sample by a parabola through the peak.
  - **Acceptance.** A pair is kept when the correlation is at least 0.70. The weight is the squared correlation.
- **HypoDD.**
  - Settings: the 1D Hadley–Kanamori southern California model, with P velocities of 5.5, 6.3, 6.7 and 7.8 km/s above and below interfaces at 5.5, 16 and 32 km, and Vp/Vs = 1.73. LSQR, with station elevations used.
  - Weighting: four sets of four iterations, moving from catalogue-dominated to correlation-dominated weights with residual and distance cutoffs. These follow the HypoDD examples and are listed in `config_seq.py`.
  - Damping: the smallest of 20, 40, 70, 100 and 150 that keeps the condition number at or below 80 in the last iteration.
- **Plane fit.** The input is the relocated aftershocks after the mainshock, excluding the mainshock itself. The fit is an orthogonal-regression plane, the smallest principal axis, in local east, north and up kilometres. A robust refit uses Tukey bisquare weights on the orthogonal distances. The outputs are strike and dip by the right-hand rule, planarity (λ3/λ2) and spread.
- **Reference mechanisms.** The preferred moment tensor is CI TMTS, Mw 5.01. Its nodal planes, computed here from the tensor, are strike 312.9°/dip 50.9° (dipping north-east) and 95.0°/45.8° (dipping south). The same calculation reproduces the published nodal planes of the two USGS solutions, which are reported for comparison.
- **Uncertainty.** Each of these is a full rerun:
  - a station jackknife, dropping each station with at least 5% of the observations in turn;
  - 50 bootstraps resampling event pairs with replacement, with seed 20261214;
  - a second velocity model, the same model with a 3 km layer at Vp = 4.5 km/s on top, standing in for basin sediments.
- **Synthetic recovery test**, run before the real relocation is interpreted:
  - Project each event's catalogue hypocentre onto each nodal plane through the catalogue centroid.
  - Compute synthetic catalogue and correlation differential times for the same pairs and stations, with Gaussian noise at the RMS residuals of the real run.
  - Start from the real catalogue locations and relocate with the same settings.
  - The geometry counts as able to discriminate when, for each plane, the recovered plane is within 25° of the true one and closer to it than to the other nodal plane.
- **Decision rule.** A nodal plane is identified as the rupture plane only when all of these hold:
  1. the synthetic test discriminates;
  2. the relocated aftershocks have planarity λ3/λ2 ≤ 0.25;
  3. the angle between the fitted normal and that nodal plane's normal is at most 25°;
  4. at least 95% of the jackknife and bootstrap replicates are closer to that same nodal plane;
  5. the second velocity model selects the same plane.

  Otherwise the result is reported as "cannot discriminate". Absolute positions keep the catalogue's offshore bias, so no named fault is claimed. The mainshock is located by picks only. Its position relative to the foreshocks and aftershocks is reported with that caveat.
- **Checks reported:**
  - triplet closure of correlation differential times (dt_ab + dt_bc + dt_ca);
  - residual RMS before and after relocation;
  - a spot check, in which the verifier recomputes the correlations and lags of 400 randomly chosen correlation measurements (seed 20261214) from stored snippets;
  - an independent recomputation of the final residuals with separately written layered-model travel times.

## Deviations

Deviations 1–8 were recorded, and committed in `f990792`, before any relocated geometry, plane fit or decision-rule output was examined. Deviation 9 came later, as its entry explains. What had been seen by then:

- the pipeline counts: 233 events, 18,197 picks, 2,881 linked pairs, 135,578 catalogue and 24,332 correlation differential times, and triplet closure of 1.1 ms (P) and 1.9 ms (S);
- the damping choice (20, condition number 22) and the final residual RMS (71 ms catalogue, 3 ms correlation);
- the cluster sizes;
- the synthetic recovery (within 0.5° for both planes).

1. **Clusters (clarification).** HypoDD split the linked events into a main cluster of 222 events and a separate cluster of 9: `ci41583224`, `ci41583240`, `ci41583248`, `ci41583256`, `ci41583264`, `ci41583272`, `ci41583288`, `ci41583368` and `ci41583376`. Double differences do not constrain positions between clusters. Every geometric quantity therefore uses the main cluster only: the plane fits, the reference point, the positions of the mainshock and the M3.2, and the bootstrap spread. After the rerun at the corrected damping (deviation 9), HypoDD relocates 232 events, 223 of them in the main cluster. The second cluster keeps the same 9 events.
2. **Mainshock correlation data (fix).** The plan locates the mainshock by picks only, but the first correlation pass did not exclude it (11 pairs). It is now excluded from the correlation measurements. HypoDD had in any case reported zero correlation data used for it. The main, synthetic and resampling runs were repeated.
3. **Jackknife (fix).** No station carries 5% of the observations; the busiest, RPV, carries 4.65%. The jackknife instead drops each of the ten stations with the most observations in turn (RPV, GOU, DJJ, PDR, BLC, BHP, LAT, CHK, SMF2, MIS). One more run drops the three southern offshore stations together (CIA, AVC, SCI2).
4. **Planarity (clarification).** The rule's planarity is λ3/λ2 of the bisquare-weighted fit. The unweighted value is also reported. If the two disagree on the 0.25 condition, the result is "cannot discriminate".
5. **Exit codes (fix).** Every HypoDD run must now exit with status 0 and write a fresh `hypoDD.reloc` with more than 100 events. Per-run results are saved as the runs proceed.
6. **Added checks, not pre-registered.** These are reported but do not enter the decision rule.
   - A model-error synthetic test: data generated with the second (basin) model and inverted with the primary model.
   - A relocation with a smooth-gradient version of the primary model in 1 km layers, which removes the 5.5 and 16 km interfaces. A first try with 0.5 km layers exceeded HypoDD's 50-layer limit and did not run.
   - A check for pile-ups or gaps in relocated depths near those interfaces.
7. **Chance baseline.** A uniformly random plane normal lies within 25° of one given nodal-plane normal with probability 1 − cos 25° ≈ 9%, and within 25° of either with about 19%.
8. **Exploratory fallback, used only if the rule gives "cannot discriminate".** Refit the plane using only the main-cluster aftershocks within 2 km horizontally of the relocated mainshock, labelled exploratory.
9. **Damping rule applied to the wrong cluster (fix, found after the first decision output had been seen).** HypoDD relocates each cluster in turn. The code read the condition number of the last-relocated cluster, the 9-event one, which was 22, instead of the main cluster's, which was 572 at damping 20. A post hoc damping test exposed this. Under the rule as written, the main cluster's condition numbers are:

   | Damping | 20 | 40 | 70 | 100 | 150 |
   | --- | ---: | ---: | ---: | ---: | ---: |
   | Condition number | 572 | 274 | 132 | 86 | 57 |

   The rule therefore selects damping 150. The run-summary residuals used for the synthetic noise had also come from the small cluster. They now come from the main cluster. All relocation runs were repeated at the corrected settings. The superseded damping-20 outcome is reported in the README beside the corrected one: a plane at strike 298° and dip 23°, 28.8° from the north-east nodal plane, giving "cannot discriminate".
10. **Clipping premise (clarification, after Part A results).** The 7.5 × 10⁶-count flag assumed 24-bit full scale. The BH channels here are decimated products and reach 1.08 × 10⁷ counts, so the flag is not a clipping test. The pre-registered flags are still reported, beside two added measures: the number of samples within 0.1% of each window's peak (a flat top) and the peak ground velocity, which is the counts divided by the channel's `Scale` in `data/stations.txt`.
11. **Omori fit numerics (fix, after Part A results).** The closed-form integral (a^(1−p) − b^(1−p))/(1−p) is unstable near p = 1, and the optimiser stopped at p = 1.000. An independent likelihood profile showed the optimum near 1.04. The integral now uses `expm1`, the fit uses Nelder–Mead, and the verifier uses a separate series form near p = 1.
12. **Detection matching (added, not pre-registered).** Every detection in window A is matched by time against the whole 10 km snapshot (2 s) and a 150 km regional ComCat query (5 s, `data/comcat_regional_A.csv`), to count the detections that match no catalogued event.
13. **Convergence (added, not pre-registered).** Damping 150 and 300 were rerun with three times as many iterations per set (`python reloc.py converge`), to test whether the damping dependence comes from stopping early.
