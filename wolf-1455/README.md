# Wolf 1455 as a candidate five-star system

[Research paper (PDF)](paper/wolf-1455.pdf) | [LaTeX](paper/wolf-1455.tex) | [Build instructions](paper/)

**Reproducible computation · 15 December 2026**
**System architecture and companion masses remain inconclusive.**

**[Spectral separation, six-band photometry and binding](SEPARATION.md)**

A luminous companion to A is now favored. Oppositely shifting copies of a shared spectrum lower held-out squared error by 5.17% versus one shift and 1.13% versus variable line width. A is 0.61 mag brighter than its local comparison sample. Two completely free spectra predict worse than one. The result depends on the assumed spectral similarity.

In B, a fast secondary signature repeats in both wavelength halves. A stationary third pattern predicts slightly better than a moving one. The slow amplitudes disagree with the photometric mass model. The wide pair could be bound, but its depth is poorly constrained. **Five bound stars remain unconfirmed.** [Separation output](disentangle.txt) | [Contamination controls](controls.txt) | [Mass and binding tests](colors.txt) | [Field comparison](field.txt)

### Earlier single-tracer tests

**[Gaia mass estimates](data/nss_masses.csv) and [single-tracer amplitude test](mass_test.txt).** Gaia DR4 already treats B as a hierarchical triple. Its conditional lower mass fields are 0.125 and 0.139 solar masses for the inner and outer companions. For A the fields span 0.067–0.684 under different light assumptions. The dark-companion fit gives 0.071 solar masses, below the 80 Jupiter mass reference. If all the velocity variation traces the primary, the four estimates instead give 0.107–0.207 solar masses and require the companion to supply 4.4–14.4% of the G-band light on the primary side of the barycenter. These conditional light fractions can be misleading if the lines are blended, as the separation test suggests. A [different template](stress.txt) gives a full-band median amplitude of 2.71 km/s across folds, below the 3.14 km/s reference. The classification depends on the extraction method. See [assumptions and archive queries](SOURCES.md#companion-masses-and-additional-spectroscopy).

**[Follow-up with NGTS, ZTF, 2MASS and TESS](FOLLOWUP.md)** A roughly 2.95-day brightness cycle recurs across telescopes. A new fit using B alone favors a much larger relative redshift at the disputed Gaia visit. The archive search yielded no independent velocity series for confirmation.

Wolf 1455 (LDS 845) is a known visual double in Orion. Gaia measured a slow wobble in each point of light and a much faster velocity cycle in B. The question here is whether **the source of the 2.81-day signal in B also moves on the 548-day orbit**. If so, B could itself be a close pair orbiting a third body. A separate companion to A would bring the proposed total to five.

Using the shape and timing of B's slow sky orbit improves predictions for two measurements extracted from those spectra. **The published velocity column gives a conflicting result.** All three analyses use the same visits.

| Velocity measurement in B | Fast cycle alone | With slow orbit | Groups improved |
|---|---:|---:|---:|
| Published Gaia velocities | 5.80 | 6.21 | 9/19 |
| Lines outside the calcium triplet | 4.63 | 3.49 | 11/19 |
| Bright calcium cores | 4.81 | 2.16 | 14/19 |

Entries are root mean square (RMS) prediction errors in km/s across 24 visits. Smaller is better. Each fit leaves out one group of nearby visits. The slow orbit contributes one signed scale factor fitted on the remaining velocities. Its period, phase, eccentricity and projected orientation come from astrometry. The fast period is refined within the already identified peak. These are exploratory checks conditional on that choice.

![The errors remaining after fitting the fast cycle follow the slow sky prediction most clearly for the bright calcium cores.](comparison.svg)

## What was already known

Gaia DR4 published all three orbital periods and modeled the hierarchy in B. This study remeasures them, tests how they fit together and identifies a discrepancy between the tabulated and re-extracted velocities. The three signals do not establish priority for the proposed interpretation. The [search record](SOURCES.md) lists the names, catalogs and literature checked.

| Measurement | Fit from individual observations | Gaia DR4 solution |
|---|---:|---:|
| A, motion of the center of light | 387.12 d | 388.02 d |
| B, motion of the center of light | 547.94 d | 547.43 d |
| B, line-of-sight velocity | 2.807663 d | 2.807611 d |

The sky fits use 77 transits of A and 73 of B. They place the pair at about 40.2 pc, separated by 6.31 arcseconds or 254 au in projection. Their parallaxes are 24.89 and 24.84 milliarcseconds (mas). Their relative sky motion is 2.40 km/s, requiring at least 0.82 solar masses for binding even before accounting for depth and radial motion. The sources could be bound. That calculation alone cannot establish it.

## What gives confidence and what limits it

* **Annual confusion.** A's period is close to one year. In five chronological holdouts the training fits returned 386.66–388.02 days for A and 546.34–548.67 days for B. The orbits predicted positions to 0.093 and 0.246 mas RMS, respectively. A yearly ellipse with a harmonic gave 0.818 and 5.018 mas. Gaia's primary A orbital row has nonzero flags. The alternative solution used in the table has zero flags.
* **A separate check on A.** Adding A's sky orbit to a constant velocity reduced the held-out error from 4.40 to 2.56 km/s in the published velocities. Re-extractions from A's spectra also improved, but the amplitude depends on which lines are used.
* **A fast signal in B.** All 24 leave-one-visit-out scans of Gaia's velocities recovered the peak within 0.002 days. Both spectral measurements also peak at 2.807663 days. Their correlation is 0.987. Even with strictly disjoint input pixels they share the instrument, calibration and observing times.
* **A link to the slow signal.** The improvement survives using disjoint pixels, changing the line windows, adding a harmonic to the fast fit, and dropping the two visits with the largest published velocity uncertainties. Replacing B's slow template with A's orbit, a linear trend or either tested annual term did worse for both spectral measurements.
* **A serious discrepancy.** At BJD(TCB) 2455197.5 + 2302.09346, Gaia gives 15.78 km/s while the two spectral proxies give 53.50 and 48.50 km/s on their respective scales. Removing the two least precise published visits changes the published comparison to a small gain (3.19 to 3.13 km/s). The main table retains every visit. The two extractions imply slow semi-amplitudes of 4.85 and 5.84 km/s, above the 3.04 km/s predicted if the measured light center follows the spectroscopic primary exactly. Line blending, activity, light from multiple bodies or an inadequate orbit model could matter. The re-extracted velocities have no calibrated absolute zero point.
* **No independent eclipse confirmation.** The largest brightness peaks in the blended TESS aperture were at 1.478 and 2.955 days in sectors 6 and 32. B's Gaia G-band peak in the 2.5–4 day window was 3.262 days. The short period adds little to the conditional astrometric holdout for B.
* **Five stars remain a hypothesis.** In particular, A's wobble could arise from a substellar companion under some mass and light assumptions. No extra body is counted from a fitted acceleration or jerk. A nearby entry linked to A has a parallax of just 0.40 mas and appears to lie in the background.

The most useful next observation would be spatially separated, high-resolution spectroscopy of A and B. Sample multiple phases of B's 2.81-day cycle at several points along the 548-day cycle. Test whether the fast orbit's mean velocity follows the slow curve in absorption lines as well as the calcium cores. Absolute systemic velocities and resolved imaging would help test binding and light dilution.

## Reproduce the analysis

From this directory with Python 3.13 (tested on CPython 3.13.17), run

```sh
python -m pip install -r requirements.txt
python replay.py
```

The replay checks the [source and output hashes](SHA256SUMS) and [input hashes](data.sha256), runs the analyses offline, verifies six regenerated separation products, and compares the regenerated [per-visit predictions](velocities.csv) numerically. Its last line is

```text
PASS: all 24 velocity rows and the three prediction comparisons reproduced.
```

Read the [methods and limitations](METHODS.md), [data sources](SOURCES.md), [period recovery](run.txt), [velocity checks](spectra.txt) and [sensitivity checks](stress.txt). Run `python figure.py` to regenerate the chart from the CSV.

OpenAI Codex conducted the search, analysis, programming and writing at Aafi Khan Malek's direction. This report has not been peer reviewed. Code is under MIT and original notes are under CC BY 4.0. Observational data and catalog extracts retain their source terms. Credit ESA/Gaia/DPAC, NASA TESS via MAST and SIMBAD at CDS.
