# First sightings and peak flight dates in three spring butterflies

**Status: reproducible computation.** For Orange-tip, the long-running UK Butterfly Monitoring Scheme sites support agreement within a working tolerance of one day per decade. Green Hairstreak and Dingy Skipper remain inconclusive at that tolerance. Removing the first two spring visits in a separate visit-level dataset shifted reported Orange-tip first sightings more often than peak dates.

## Short paper

The [three-page PDF](paper/butterfly-phenology.pdf) and [LaTeX source](paper/butterfly-phenology.tex) report the long-term trends and visit-removal experiment. The abstract's numerical claims, tables and figure are generated from the saved analysis. The command below checks that the committed results still match. Run it from this directory.

```sh
python paper/generate_results.py --check
cd paper
SOURCE_DATE_EPOCH=1796169600 tectonic -X compile butterfly-phenology.tex
```

The PDF was built with Tectonic 0.17.0+20260731. A second build from the PR sources matched the inspected PDF byte-for-byte. The PDF and its LaTeX inputs are included in `SHA256SUMS.txt`.

## Long-term trends

The unit is a site and the input is the 1976–2024 UKBMS phenology release. Both measures use the same site-years. We fit straight lines to recorded first and peak days separately at each site, restricted to at least 20 years of paired observations spanning at least 25 years. The estimate is the median of the site-level differences, with a 95% percentile interval from 5,000 resamples of 100 km British National Grid squares. The one-day tolerance is an exploratory choice made during this follow-up.

| Species | Sites | Median first slope | Median peak slope | Median first minus peak, with 95% interval |
| --- | ---: | ---: | ---: | ---: |
| Orange-tip | 218 | −3.14 | −3.09 | −0.18 [−0.59, +0.35] |
| Green Hairstreak | 62 | −1.87 | −2.38 | +0.21 [−0.44, +1.11] |
| Dingy Skipper | 81 | −1.59 | −1.49 | −0.08 [−1.01, +1.26] |

Slopes use days per decade. Site medians and the median paired difference are calculated separately. The first two columns with slopes come from the pilot check. The follow-up pairs sites before and after the 1994 split, requiring eight paired years spanning at least 10 in the early window and 15 spanning at least 18 in the late window. For Orange-tip, the median change in the first-minus-peak slope was +0.38 [−1.54, +4.22] across 49 sites. The other same-site sets had 17 and 15 sites respectively, and both intervals also included zero. [UKBMS phenology release](https://doi.org/10.5285/b9d237fc-5a79-4449-bcee-34c52d87608f)

## Sensitivity to slope estimator and spatial block size

Using the same sites and paired years, we recalculated site slopes using the Theil–Sen median of all pairwise slopes. We repeated the bootstrap using 100 km and 200 km spatial blocks. Orange-tip stays within the ±1 day/decade margin for both estimators and both block sizes. Its Theil–Sen interval at 200 km is [−0.73, +0.38]. Green Hairstreak meets the margin with Theil–Sen [−0.72, +0.38] but crosses it with ordinary least squares. Dingy Skipper remains unresolved at the stated margin. The manuscript reports these qualifications.

```sh
python check_trend_sensitivity.py inputs/ukbms-2024.zip matched-phenology-results.json trend-sensitivity.replay.json
```

## Sensitivity to a common calendar window

We also fit the same paired dates over 1990–2024, requiring data in the first and last five years of that window. Requiring at least 25 or 30 paired years retained 113 or 79 Orange-tip sites. Four of the eight window combinations of coverage threshold, slope estimator and spatial block size stayed within the exploratory ±1 day/decade margin. For the 30-year subset the Theil–Sen estimate was −0.55 days/decade. Its interval was [−1.14, −0.01] with 100 km blocks and [−0.93, −0.01] with 200 km blocks. Fitting the full time series on these same sites kept all four ordinary-least-squares intervals inside the margin. Neither of the other species met the margin on the restricted calendar window. This check qualifies the full-record Orange-tip finding and shares the same UKBMS data.

```sh
python check_butterfly_calendar_window.py inputs/ukbms-2024.zip matched-phenology-results.json calendar-window.replay.json
```

## Survey-effort experiment

We joined counts to confirmed visits in the Natural England LTMN006 workbooks. We selected April–June site-years with at least nine distinct confirmed visit dates, a first visit within the first 12 days of April, a visit at day 80 or later, and at least three dates with positive counts. A missing count on a confirmed visit was treated as zero. The peak is the earliest date with the maximum count. Three Orange-tip positive count keys had no matching confirmed visit and were excluded from the calculation.

| Species | Sites | Site-years | First date moved | Peak date moved | Mean shift in days, first / peak |
| --- | ---: | ---: | ---: | ---: | ---: |
| Orange-tip | 38 | 340 | 112 (32.9%) | 19 (5.6%) | +4.16 / +1.03 |
| Green Hairstreak | 22 | 111 | 14 (12.6%) | 2 (1.8%) | +1.65 / +0.30 |
| Dingy Skipper | 14 | 117 | 0 | 0 | 0 / 0 |

The table drops the first two visits. Resampling whole monitoring sites 10,000 times gave a mean first-minus-peak delay of 3.13 days [2.24, 4.15] for Orange-tip and 1.35 days [0.22, 3.05] for Green Hairstreak, with 95% percentile intervals. Both dates were unchanged in every selected Dingy Skipper site-year, so its empirical bootstrap interval is degenerate. With 99 random two-visit removals per site-year, Orange-tip average delays were 1.72 days for first sightings and 0.35 days for peak dates. This is a sensitivity experiment on recorded visits. The UKBMS trend estimates describe recorded dates, and the experiment does not measure actual emergence or reconstruct changes in historical survey effort. [Natural England LTMN006 workbooks](https://publications.naturalengland.org.uk/publication/5692468885979136)

## Replay

Verified with CPython 3.13.17, NumPy 2.5.5, pandas 3.1.2 and xlrd 2.0.2. The resampling and visit-removal runs use seed 20261202. Run from this directory.

```sh
python -m pip install -r requirements.txt
python fetch_inputs.py inputs inputs.json
python compare_butterfly_dates.py inputs/ukbms-2024.zip butterfly-pilot.replay.json
python matched_phenology.py inputs/ukbms-2024.zip matched-phenology.replay.json
python mask_spring_visits.py inputs/ltmn-weekly.xls inputs/ltmn-visits.xls visit-removal.replay.json
python cluster_visit_sensitivity.py visit-removal.replay.json effort-cluster.replay.json
python verify_results.py
```

Compare the replay files as JSON with `butterfly-pilot.json`, `matched-phenology-results.json`, `visit-removal-results.json` and `effort-cluster-results.json`. Floating-point results may differ at the final digits across platforms. The verifier checks artifact hashes and independently recalculates several summaries from result rows.

Contains UK Butterfly Monitoring Scheme (UKBMS) data © copyright and database right Butterfly Conservation, the Centre for Ecology & Hydrology, British Trust for Ornithology, and the Joint Nature Conservation Committee. Botham, M. S., Middlebrook, I., Heywood, J., Harrower, C. A., Milborrow, J., & Roy, D. B. (2025), *United Kingdom Butterfly Monitoring Scheme: phenology 2024*, NERC EDS Environmental Information Data Centre.

OpenAI Codex assisted with the design, public archive retrieval, analysis scripts, verification and drafting under Aafimalek's direction.
