# The foreshocks of the 2026 Mw 5.0 Santa Monica Bay earthquake, searched by template matching

**Field:** seismology (earthquake detection, foreshocks).
**Status:** reproducible computation from public seismic data. The analysis plan was committed before any waveform was scanned. Every number below can be recomputed from the committed files with one command, and from the raw waveforms with a pinned pipeline.

On 28 November 2026 at 17:30:29 UTC, an Mw 5.0 thrust earthquake struck about 5 km off Manhattan Beach, under Santa Monica Bay (ComCat [`ci41581136`](https://earthquake.usgs.gov/earthquakes/eventpage/ci41581136)). Five days earlier, on 23 November at 05:17 UTC, an M3.2 occurred at the same spot. We ran a template-matching (matched-filter) search of continuous data from the eight nearest broadband stations. It asked two questions. Did the catalogue miss part of the foreshock sequence? Did the activity speed up toward the mainshock?

## Findings

1. **The search found no secure new foreshock. The network catalogue already held essentially the whole sequence.** The window runs 5.55 days, from 1 h before the M3.2 to the mainshock. In it, the templates detected 10 events. The templates come from catalogued events within 3 km of the epicentre at 8–20 km depth, and the detections themselves are not relocated. The catalogue lists 8 events in that volume, and the search found all 8, at 10.0 to 39.7 times the detection noise level (the MAD). The other two detections are small (magnitude about 1.0–1.1) and marginal (9.1 and 9.5 times the MAD). Time-reversed templates raise false alarms at that level about 0.08 times per day, so the window has 0–2 genuine additions. Neither candidate matches any ComCat or SCEDC event within 300 km and 2 minutes, nor any M ≥ 5.5 earthquake worldwide in the 20 minutes before. The one at 06:47:30 is 24 s after a catalogued M2.1 in the M3.2 burst, which makes it the more plausible of the two.
2. **No precursory swarm was detected before the M3.2.** The week before it gave one marginal detection (M ≈ 0.6, 9.2 × MAD) and no catalogued event. An equal-length control window six weeks earlier gave none. Templates had at least 8 valid channels for 99.96% or more of every window. For events whose waveform matches a template, injection tests put the detector's 90% threshold at a median of M 0.7.
3. **The foreshocks came in one burst, then almost nothing.** Seven of the ten detections fall within 90 minutes of the M3.2. The rest are one M1.9 event 20 hours later, one marginal event on 25 November, and one M1.5–1.7 event 2 h 54 min before the mainshock. Nothing was detected in the 71.6 hours before that last event. Its waveform matches the 23 November foreshock cluster best: the network correlation with the M1.97 foreshock template is 0.69. This suggests it came from the same patch.
4. **Whether the activity sped up is inconclusive.** An Omori–Utsu decay was fitted to the eight detections after the M3.2, excluding the final 24 h. It predicts 0.095 events in that last day, and one was observed. The Poisson probability is 0.091, which is not significant under the pre-registered 0.05 rule. At 12 × MAD, the marginal 25 November detection drops out and the fitted decay steepens. The probability then becomes 0.022. The test plugs in point estimates from 6–8 tightly clustered events, and both values rest on a single M1.5–1.7 event. Neither supports a firm claim either way.

![Detections and catalogue, 16–28 November](figure.png)

## Results table

Primary detector: forward templates, 9 × MAD, with detections from all templates merged. Rates carry exact Poisson 95% intervals. [All numbers](results.json)

| Window (UTC) | Days | Detections | Catalogued in volume | Rate per day (95% CI) | Time-reversed detections |
| --- | ---: | ---: | ---: | --- | ---: |
| B: 16 Nov 00:00 – 23 Nov 04:17 | 7.18 | 1 | 0 | 0.14 (0.004–0.78) | 0 |
| F: 23 Nov 04:17 – mainshock | 5.55 | 10 | 8 | 1.80 (0.86–3.31) | 0 |
| C: 5 Oct 00:00 – 17 Oct 17:30 | 12.73 | 0 | 0 | 0 (0–0.29) | 2 |

The F rate exceeds the C rate, with a one-sided exact conditional test giving p = 6.7 × 10⁻⁶. It exceeds the B rate with p = 0.0016 and a rate ratio of 12.9 (95% CI 1.8–561). These excesses are the M3.2 burst itself.

The ten foreshock-window detections:

| Origin time (UTC) | Magnitude (this study) | Network CC | × MAD | In catalogue |
| --- | ---: | ---: | ---: | :-: |
| 2026-11-23 05:17:41.12 | 3.20 | 1.00 | 39.7 | yes (M3.2) |
| 2026-11-23 05:21:38.96 | 1.97 | 1.00 | 35.3 | yes |
| 2026-11-23 05:26:53.17 | 1.83 | 1.00 | 30.1 | yes |
| 2026-11-23 05:59:31.51 | 1.61 | 1.00 | 21.0 | yes |
| 2026-11-23 06:47:02.37 | 1.88 | 0.45 | 13.8 | yes (M1.69) |
| 2026-11-23 06:47:05.65 | 2.00 | 0.35 | 10.0 | yes (M2.14) |
| 2026-11-23 06:47:30.30 | 1.08 | 0.33 | 9.5 | **no** |
| 2026-11-24 01:37:55.60 | 1.88 | 1.00 | 29.0 | yes |
| 2026-11-25 15:00:57.47 | 1.04 | 0.22 | 9.1 | **no** |
| 2026-11-28 14:36:56.11 | 1.47 | 0.69 | 24.3 | yes (M1.7) |

A network correlation of 1.00 means a template detected its own event. "Uncatalogued" is relative to the ComCat snapshot frozen on 13 December 2026.

## Detector checks

| Check | Result |
| --- | --- |
| Self-detection: templates whose events were scanned | 40 of 40 re-detect themselves, all at 1.00 |
| Recall: catalogued events in B, F and C, using only templates from outside those windows (mostly aftershocks) | 8 of 8 recovered (M1.61–3.2) |
| False alarms: all templates time-reversed, same threshold and association | 0 in B, 0 in F, 2 in C (at 9.1 and 9.4 × MAD) |
| Injection threshold (not pre-registered; best case with template-identical waveforms in real noise) | Median M50 = 0.5, median M90 = 0.7 (quartiles 0.62–0.78) over 101 templates |
| Data coverage (not pre-registered) | Every template had at least 8 valid channels for at least 99.96% of B, 99.99% of F and 100% of C |
| Diurnal noise | Hourly RMS varies by a factor of 1.1 to 3.9 by station, loudest 07–10 local time. The acceleration test compares whole 24 h blocks. C spans the same weekdays and UTC hours as B and F together. Its local hours are one hour later, because daylight time ended on 1 November |

## Robustness

| Variant | B / F / C detections | Acceleration test: predicted, observed, probability |
| --- | --- | --- |
| Primary, 9 × MAD | 1 / 10 / 0 | 0.095, 1, 0.091 |
| 12 × MAD | 0 / 8 / 0 (all catalogued) | 0.022, 1, 0.022 |
| 8 × MAD | 18 / 23 / 32 | 1.76, 2, 0.52 |
| 9 × MAD with M ≥ Mc = 2.1 | 0 / 1 / 0 | test not possible: no events to fit |

At 8 × MAD, the time-reversed templates give almost as many detections (15 / 18 / 30) as the forward ones. That threshold is noise-dominated, and its acceleration result means nothing. The pre-registered completeness cut, maximum curvature plus 0.2, gives Mc = 2.1 from only 11 detections. It leaves only the M3.2, so the cut cannot test anything here.

## Follow-up: aftershocks and relocation

A second pre-registered study is in [`sequence/`](sequence/). It scanned the first 13.2 days of aftershocks with the same detector, which made 382 detections. 217 of them match no catalogued event, almost all below M1.5, and at least 101 still match none at a threshold with no time-reversed false alarms. The aftershocks decay with Omori p = 1.04 ± 0.08. The study also relocated 232 catalogued events with HypoDD. The pre-registered plane test cannot tell which nodal plane of the mainshock ruptured, because the relocated geometry depends on the damping and the number of iterations.

## What this does and does not show

It shows that a standard template-matching search, run as specified in advance, adds no secure event to the catalogued foreshock sequence of this earthquake. Two marginal candidates remain, at the false-alarm level. It finds no swarm in the week before the M3.2 and no sustained activity in the days before the mainshock. The earthquake's precursory seismicity within 3 km is thus the M3.2 burst and one small event three hours before the mainshock. The pre-registered test does not detect acceleration.

It does not identify the fault, and it does not relocate events. The mainshock depth differs between the published solutions (8 to 17.5 km). A first-motion mechanism also disagrees with the moment tensors. It does not cover the aftershocks. It cannot exclude events smaller than the injection threshold, or events whose waveforms differ from every template, for example from more than about 1 km away. The injection threshold is a best case. Real events correlate less well with a template than an injected copy of it.

We searched for earlier work on 13 December 2026. The search covered:

- news coverage;
- every product on the USGS event page (key-points text, event-sequence, aftershock forecast and links);
- web searches naming SCSN, Caltech, Temblor, SCEC, AGU, ESSOAr, EarthArXiv and *Seismological Research Letters*.

We found no template-matching or foreshock analysis of this sequence. The nearest item was a general [SCEC 2026 poster](https://central.scec.org/meetings/2026/am/poster/143) on foreshocks in high-sensitivity catalogues. Seismologists quoted after the mainshock called the M3.2 a foreshock ([CNN](https://www.cnn.com/2026/11/28/us/earthquake-california), [KTLA](https://ktla.com/news/earthquakes/could-a-bigger-earthquake-follow-manhattan-beach-5-0-quake/), [Santa Monica Observer](https://www.smobserved.com/story/2026/11/23/news/earthquake-shakes-santa-monica-bay-los-angeles-county-sunday-night/10236.html)). The coverage did not analyse it further.

## Data

| Input | Source | Frozen copy |
| --- | --- | --- |
| Catalogue | USGS ComCat, all events within 15 km of the mainshock epicentre, 1 September – 13 December 2026 | [`data/comcat.csv`](data/comcat.csv) (274 rows, retrieved 13 December 2026) |
| Phase picks | SCEDC FDSN event service, preferred-origin arrivals at the eight stations | [`data/picks.csv`](data/picks.csv) (2,191 picks for 164 events) |
| Waveforms | SCEDC FDSN dataselect, BHZ, BHN and BHE at 40 samples/s, at CI.PDR, LAF, RPV, BHP, LCG, SMF2, WTT2 and FMP, 12–22 km from the epicentre | Not committed (4.2 GB). [`data/waveform_manifest.json`](data/waveform_manifest.json) has the SHA-256 of every raw response and of its decoded samples |

The catalogue query URL and the hashes of the 164 raw QuakeML responses are in [`data/catalog_manifest.json`](data/catalog_manifest.json).

## Method

[`PLAN.md`](PLAN.md) was committed (`f71ccfc`) before any waveform was correlated, with the settings frozen in [`config.py`](config.py). It records four later deviations, none of which changes a threshold, window, template rule or test:

- a fix for an artefact at UTC day boundaries, found in the first scan;
- a fix that resamples all data onto one absolute 20 sample/s grid, after a partial dry run failed the pre-registered self-detection check;
- two clarifications.

In short, the pipeline works as follows.

- **Templates.** Candidates are the catalogued events within 3 km of the mainshock epicentre at 8–20 km depth, from 1 October to 12 December 2026. Each must be isolated from other catalogued events by at least 15 s, and the first hour after the mainshock is excluded. Each template uses 3 s windows: on BHZ from 0.5 s before P, and on BHN and BHE from 0.5 s before S. A channel is kept if its window has at least 3 times the pre-P noise RMS, and a template needs at least 8 kept channels. 101 of 164 candidates qualify.
- **Detection.** The data are bandpassed at 2–8 Hz and resampled to 20 samples/s. The detection statistic is the mean normalised cross-correlation over valid channels aligned by moveout, with at least 8 channels required. The threshold is 9 times the median absolute deviation of that statistic for that template and day. Detections from different templates within 2 s count as one event.
- **Magnitude.** A detection takes the template's catalogue magnitude, plus the median log10 amplitude ratio over channels with correlation at least 0.3.

## Reproduce

Use Python 3.13 and the pinned packages in [`requirements.txt`](requirements.txt), and run from this directory. The full chain downloads 4.2 GB and took several hours on a shared 8-core laptop:

```sh
python fetch_waveforms.py days
python fetch_waveforms.py tails
python fetch_waveforms.py templates
python matched_filter.py templates      # data/templates.{json,npz}
python matched_filter.py scan           # data/candidates_raw.csv
python matched_filter.py exact          # data/candidates.csv, data/detections.csv, data/snippets.npz
python noise_hours.py                   # data/hourly_noise.json
python injection.py                     # data/injection.json
python coverage.py                      # data/coverage.json (uptime; catalogue queries need network)
python analyze.py results.json
python make_figure.py
python verify_results.py results.json
```

`fetch_catalog.py` re-queries the catalogue and overwrites the frozen snapshot, which changes over time. Skip it to reproduce these numbers.

The check that needs no download takes seconds. It runs in CI on every change to this folder:

```sh
pip install numpy==2.5.5 scipy==1.18.1
python analyze.py replay.json
python verify_results.py replay.json
python verify_results.py results.json
```

```text
[1] 24 file hashes checked
[2] 197 detections recomputed from snippets
[3] 7 association tables reproduced
[4] statistics recomputed; Mc = 2.1
ALL CHECKS PASSED
```

[`verify_results.py`](verify_results.py) uses only NumPy and the Python standard library, and it shares no code with the pipeline:

- It checks the SHA-256 of every committed input and output against [`SHA256SUMS.txt`](SHA256SUMS.txt).
- For every primary and time-reversed detection, it recomputes each channel's correlation, the network mean, the threshold test and the magnitude from the stored template and data snippet.
- It re-runs the cross-template association for every threshold and subset.
- It recomputes the counts, Poisson intervals and rate tests with its own incomplete-gamma and incomplete-beta code, and refits the Omori–Utsu model with its own optimiser.
- It rechecks the recall, the local-hour counts and the injection summaries.

The MAD needs a full day of correlations, so the verifier uses the stored values. A full re-run recomputes them, and the injection noise samples reproduce them (median ratio 0.99).

## Files

| File | Contents |
| --- | --- |
| [`PLAN.md`](PLAN.md), [`config.py`](config.py) | Pre-registered plan, deviations, frozen settings |
| [`fetch_catalog.py`](fetch_catalog.py), [`fetch_waveforms.py`](fetch_waveforms.py) | Data retrieval with hashing |
| [`matched_filter.py`](matched_filter.py) | Processing, templates, scan, exact recomputation, association, magnitudes |
| [`analyze.py`](analyze.py), [`noise_hours.py`](noise_hours.py), [`injection.py`](injection.py), [`coverage.py`](coverage.py) | Pre-registered outcomes and the added checks |
| [`verify_results.py`](verify_results.py) | Independent verifier |
| `data/candidates.csv` | Every peak at 8 × MAD or above, recomputed in double precision |
| `data/detections.csv`, `data/snippets.npz` | Associated detections, and data snippets for every 9 × MAD detection |

## Credit and AI disclosure

Anthropic Claude (Opus 5.5, in Claude Code) chose the question, retrieved the data, wrote the code and the plan, ran the analysis and checks, and drafted this report, under the direction of [Aafi Khan Malek](https://github.com/Aafimalek). Seismic data come from the Southern California Seismic Network (network code CI, [doi:10.7914/SN/CI](https://doi.org/10.7914/SN/CI)), served by the Southern California Earthquake Data Center ([doi:10.7909/C3WD3xH1](https://doi.org/10.7909/C3WD3xH1)). The catalogue comes from the USGS ANSS ComCat.
