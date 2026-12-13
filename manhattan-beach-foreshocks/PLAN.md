# Analysis plan (fixed before any waveform scan)

Written 13 December 2026, before any continuous waveform was correlated. The numeric settings are frozen in [config.py](config.py). Any later change is listed under "Deviations" at the end of this file, with its reason.

## Question

Was the 28 November 2026 Mw 5.0 earthquake under Santa Monica Bay (ComCat `ci41581136`, 17:30:29 UTC) preceded by more foreshock activity than the network catalogue lists? If so, did that activity decay after the M3.2 event of 23 November at the same location, or did it speed up toward the mainshock?

What we already knew when writing this plan: the ComCat catalogue lists an M3.2 on 23 November 2026 at 05:17 UTC within 1 km of the mainshock epicentre, a few M1.6–2.1 events in the following day, and one M1.7 about three hours before the mainshock. News reports quote seismologists calling the M3.2 a foreshock. We found no published matched-filter or template-matching study of the sequence, in news, USGS event products or preprint searches on 13 December 2026.

## Data

- Catalogue: the ComCat CSV within 15 km of the mainshock epicentre, 1 September – 13 December 2026, frozen in `data/comcat.csv` with its query URL, retrieval time and SHA-256.
- Phase picks: the SCEDC QuakeML preferred-origin arrivals for each template candidate, reduced to the eight stations below and frozen in `data/picks.csv`.
- Waveforms: continuous 40 sample/s broadband channels BHZ, BHN and BHE of the eight closest Southern California Seismic Network broadband stations, CI.PDR, LAF, RPV, BHP, LCG, SMF2, WTT2 and FMP, all 12–22 km from the epicentre, from the SCEDC FDSN service. The raw data stay out of git. `data/waveform_manifest.json` stores the SHA-256 of each raw response and of the decoded integer samples.

## Templates

Template candidates are all ComCat `ci` events within 3 km epicentral distance of the mainshock, at 8–20 km depth, between 1 October and 12 December 2026, excluding:

- the mainshock and any event in the first hour after it;
- any event with another catalogued event within 15 s.

For each candidate and station, the P window is on BHZ and the S window on BHN and BHE. Each window starts 0.5 s before the catalogue pick and lasts 3.0 s. A missing S pick is predicted from the P travel time with Vp/Vs = 1.73. A station without a P pick is skipped. A channel is kept when the RMS in the window is at least 3 times the RMS in the 5 s before P minus 0.5 s. A template is kept when at least 8 channels pass.

## Processing and detection

1. Split each channel at data gaps. Detrend and taper each segment, then apply a 2–8 Hz, 4-pole zero-phase Butterworth bandpass. Decimate to 20 samples/s and mark gap samples, plus 5 s on each side, as invalid.
2. For each template and channel, compute the normalised cross-correlation with the continuous day. Shift it by the channel's moveout relative to the template's earliest window. Set it to zero and do not count the channel where the correlation window touches invalid samples.
3. Network statistic: the mean correlation over valid channels. Only times with at least 8 valid channels are counted.
4. Threshold: 9 times the median absolute deviation (MAD) of the network statistic for that template and UTC day. Within each template, keep the highest peak per 2 s.
5. Association: across templates, merge detections within 2 s and keep the one with the highest network statistic.
6. Magnitude: the template's catalogue magnitude plus the median, over channels with correlation at least 0.3, of log10 of the least-squares amplitude ratio between data and template.

## Scan windows

All UTC. Windows B and F are adjacent. Control window C is B and F shifted 42 days earlier, so it covers the same weekdays and clock hours.

| Window | Start | End | Purpose |
| --- | --- | --- | --- |
| B | 2026-11-16 00:00:00 | 2026-11-23 04:17:41 (1 h before the M3.2) | Background in the week before |
| F | 2026-11-23 04:17:41 | 2026-11-28 17:30:29.73 (mainshock) | Foreshock window |
| C | 2026-10-05 00:00:00 | 2026-10-17 17:30:29.73 | Equal-length control, six weeks earlier |

## Checks of the detector

- **Self-detection:** every template must detect itself at its catalogue time, with the network statistic above 0.9, when its day is scanned.
- **Recall:** recompute the association using only templates whose events lie outside the scan windows. Report the fraction of catalogued events in the 3 km, 8–20 km source volume in windows B, F and C that this recovers within 2 s.
- **False alarms:** repeat the full scan with every template channel reversed in time, keeping the same moveouts, threshold and association. Report the reversed detection count per window as the false-alarm estimate.
- **Diurnal noise:** report the hourly median of the daily MAD in local time. All rate comparisons use whole 24-hour blocks, so diurnal noise affects each block equally.

## Pre-specified outcomes

1. **Counts.** Detected events in B, F and C, beside the catalogue counts in the same volume and windows. Rates per day carry exact Poisson 95% intervals.
2. **Excess.** The ratio of the F rate to the C rate and to the B rate, with an exact conditional binomial test of equal rates.
3. **Acceleration test.** Take the times of F detections after the M3.2, measured from the M3.2. Fit an Omori–Utsu rate K/(t+c)^p by maximum likelihood to detections between the M3.2 and 24 h before the mainshock. Predict the count in the final 24 h and give the Poisson probability of at least the observed count. A small probability (< 0.05) means the activity sped up beyond the M3.2's own decay. A large one means the record is consistent with decay from the M3.2.
4. **Robustness.** Repeat outcomes 1–3 with detections at or above a completeness magnitude, Mc. Mc is the maximum-curvature magnitude of all B, F and C detections plus 0.2. Also repeat them at thresholds of 8 and 12 times the MAD.

A null result is reportable. If F shows no excess over C, or no detections beyond the catalogue, we will say so and give the detection threshold reached.

## Out of scope

This study makes no fault identification, relocation or depth claim. The catalogue depths and published mechanisms of the mainshock disagree. The aftershock period is not part of the headline, because clipping and overlapping events make template matching less reliable there.

"Uncatalogued" means absent from the ComCat snapshot frozen on 13 December 2026.

## Deviations

All four were made after the first scan. Deviations 1–3 came before any outcome in this plan was computed. By then, the raw candidate peaks of the first scan had been inspected, including those for 23 and 28 November and for quiet days. Deviation 4 was triggered by a failed pre-registered check, as its entry explains. None of them changes a threshold, window, template rule or test.

1. **Day-boundary edge (implementation fix).** The first scan processed each UTC day as a separate file. Every channel then had a 5 s invalid margin at 00:00 UTC, so just after midnight the network mean came from fewer channels than at other times, and its noise was larger than the day-wide MAD allowed for. Both forward and time-reversed templates crossed 8–10 times the MAD at about 00:00:01 on 19, 22 and 28 November. We now prepend the last 61 s of the previous day before filtering. The 5 s margin is measured from the true start and end of each data segment. For the first day of each window, this needs the last 120 s of 15 November and 4 October (`python fetch_waveforms.py tails`). The rebuilt templates are byte-identical. All days were rescanned, and the first scan was discarded.
2. **Diurnal noise check (clarification).** "The hourly median of the daily MAD" cannot be computed, because the MAD is defined per day. Instead we report the median hourly RMS of the filtered BHZ data at each station by local hour (`noise_hours.py`), beside the local-hour distribution of detections. Local time is UTC−7 before 1 November 2026 (daylight time) and UTC−8 after. Window C matches B and F in weekdays and UTC hours. Its local hours are one hour later.
3. **Numerical storage (clarification).** The scan stores the network statistic in half precision while it computes each day's median, MAD and peaks. Every peak is then recomputed in double precision at its sample and the two neighbouring samples. Every threshold test and association uses the recomputed value.
4. **Common sample grid (implementation fix).** A dry run of `analyze.py` on partial scan output (16–26 November) failed the pre-registered self-detection check: templates re-detected their own events at only 0.69–0.77. Decimating each 40 sample/s trace from its own first sample had put templates and each station's continuous data on 20 sample/s grids that differed by up to 25 ms, half a sample. Every filtered segment is now resampled (Lanczos, a = 20) onto the absolute grid of whole multiples of 0.05 s, and template windows are cut on that same grid. The same 101 templates pass the selection rules. Each re-detects its own event at exactly 1.0 on every channel. All days were rescanned again. That partial dry run showed eight F detections against eight catalogued F events. These outcome numbers came from the flawed scan and were discarded.
