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

None yet.
