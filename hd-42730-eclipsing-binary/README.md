# HD 42730 is a 41-day eclipsing binary

**Field:** astronomy (stellar astrophysics, eclipsing binaries).
**Status:** reproducible computation from public NASA TESS data. Data files are pinned by SHA-256, and one command reproduces every number below. A physical eclipse model fixes the orbital period at 41.08 d and shows the orbit is eccentric. Masses await radial velocities.

## The finding

HD 42730 (HIP 29337, TIC 37500943, Gaia DR3 2897640406834644736) is a V = 8.8 G-type star at about 225 pc (Gaia parallax 4.446 ± 0.012 mas). In NASA TESS two-minute photometry it shows **five identical eclipses** spread over eight years (2018 to 2026). Each is 4.19% deep and 9.97 hours long. Together they fit a strictly periodic ephemeris:

$$T_{\rm min} = \mathrm{BJD_{TDB}}\ 2458480.51010(22) + 41.084421(4)\,E .$$

| TESS sector | cycle E | mid-eclipse (BTJD = BJD_TDB − 2457000), ±0.00013 d | O − C |
|---|---|---|---|
| 6 (Dec 2018) | 0 | 1480.5098 | −0.38 min |
| 33 (Dec 2020) | 18 | 2220.0300 | +0.51 min |
| 98 (Nov 2025) | 62 | 4027.7442 | +0.01 min |
| 107 (Aug 2026) | 68 | 4274.2508 | +0.07 min |
| 108 (Sep 2026) | 69 | 4315.3350 | −0.21 min |

Exact values and uncertainties are in [`results/eclipse_times.csv`](results/eclipse_times.csv) and [`results/ephemeris.txt`](results/ephemeris.txt). Sector 87 (December 2024) was also observed. No eclipse fell inside its observing window, and none is seen there.

![TESS light curves](figures/sectors.png)
![Eclipse profiles and phase curve](figures/eclipses_and_phase.png)

### What the data establish

1. **The eclipses repeat every 41.0844 days.** All five eclipses have the same depth (4.185% to 4.208%), duration (9.96 to 10.01 h) and ingress (3.85 to 3.92 h) when fitted separately, and their times agree with the linear ephemeris to within 0.5 minutes.
2. **No shorter period fits.** For P/2 through P/20, predicted eclipses fall inside well-covered data where the light curve is flat ([`results/alias_test.txt`](results/alias_test.txt)). For P/2 = 20.54 d, the decisive epoch is BTJD 4294.79 in sector 108: the flux there is flat to within 0.02%, where the eclipse would be 4.2% deep.
3. **The eclipses come from HD 42730.** Three checks agree:
   - SPOC estimates that other stars contribute only 0.48% to 0.65% of the flux in the photometric aperture (CROWDSAP 0.9935 to 0.9952). A contaminating star would have to dim by more than 100% to produce a 4.2% dip.
   - Every Gaia DR3 source within 126″ (6 TESS pixels) is at least 4.9 mag fainter in G than HD 42730.
   - The flux-weighted centroid moves by less than 1 millipixel (about 0.02″) during eclipse, consistent with zero in all five sectors ([`results/centroid_test.txt`](results/centroid_test.txt)).
4. **No second eclipse within the 41.08-day cycle.** 99.5% of the 41.08-day phase is covered. The deepest 10-hour dip anywhere outside the primary eclipse is 0.021%, and it is not repeated from sector to sector: it ranges from +0.018% to −0.019% at the same phase ([`results/secondary_search.txt`](results/secondary_search.txt)).
5. **The eclipse is grazing.** The profile is V-shaped, with ingress taking about 39% of the total duration. The SPOC fit gives an impact parameter of 0.99.

### The orbit: 41.08 days and eccentric (physical model)

[`twin_model.py`](twin_model.py) fits all five eclipses with **two identical, limb-darkened spherical stars**. Two observations motivate the identical-star model: the five eclipses are indistinguishable, and Gaia DR3 measures near-equal velocity amplitudes for the two stars (K₁ ≈ K₂). Results are in [`results/twin_model.txt`](results/twin_model.txt).

- **The model fits.** The reduced χ² is 1.19, against 1.80 for the trapezoid, with no structure in the residuals ([figure](figures/twin_model.png)).
- **The eclipse is grazing.** The closest approach of the two star centres is b = 1.618 R, where R is one star's radius. A full eclipse would need b < 1.
- **The crossing speed is measured.** The two stars move one stellar radius relative to each other in τ = R/v = 4.53 h. Shifting the limb-darkening coefficients by ±0.1 changes this by less than 0.1%.

**How big the stars must be.** The TIC luminosity of the unresolved pair is 13.5 ± 0.5 L☉, and the temperature is 5600 to 5850 K. Split between two identical stars, that gives each a radius of **R = 2.5 to 2.8 R☉**.

**Testing a circular 82.17-day orbit.** If the eclipses alternated between the two stars, the even-cycle and odd-cycle eclipses would be the two eclipses of an 82.17-day orbit. Their timing agrees to within half a minute and their durations agree within 0.5%, which forces the orbit to be essentially circular: e cos ω < 10⁻⁴ and e sin ω < 0.003. A circular orbit fixes the crossing speed, and with 1.1 to 1.6 M☉ per star the measured τ then implies **R = 1.5 to 1.7 R☉**. That is too small by a factor of about 1.6. Reconciling it would need either at least about 5 M☉ per star, or a temperature of 7100 to 7600 K, which contradicts the G1 spectral type and the Gaia colour (BP−RP = 0.83). **The 82-day alternative is ruled out.** A circular 41.08-day orbit fails the same way (R = 1.9 to 2.1 R☉), and it is also excluded because no second eclipse appears at phase 0.5.

**What a 41.08-day orbit requires.** Two conditions follow:
- The eclipse is faster than a circular orbit allows, so it happens closer to periastron: (1 + e sin ω)/√(1 − e²) = 1.19 to 1.47.
- The stars must miss each other at the other conjunction, so e sin ω > 0.106.

Together these give **0.17 ≲ e ≲ 0.66**.

**Conclusion.** The orbital period is the eclipse period, **41.0844 days**, and the orbit is moderately eccentric. This also rules out the Gaia DR3 eccentricity of 0.873, which would need (1 + e sin ω)/√(1 − e²) of at least 2.27.

This conclusion assumes the system has no significant third light, meaning nearly all the light comes from the eclipsing pair. If a third luminous star were present, the eclipsing stars could be smaller, and the 82-day case would have to be re-examined. The near-equal K₁ ≈ K₂ of a double-lined Gaia solution argues for two similar stars dominating the light.

### Archival photometry (weak support, before TESS)

At the TESS ephemeris propagated 80–150 cycles back:
- **ASAS-3 (2000–2009).** 9 points fall inside predicted eclipses. A matched filter on them gives 0.69 ± 0.16 of the TESS depth, peaking within ±0.5 h of the predicted times. A random-phase test, which is robust to ASAS outliers, gives only p ≈ 0.03 to 0.06, and 0.23 for the noisiest aperture.
- **SuperWASP (2006–2008).** Two nights cover predicted mid-eclipse, but neither has same-night out-of-eclipse data. With 0.02 to 0.03 mag night-to-night zero-point offsets, the result is inconclusive (+0.007 and +0.067 mag, against about +0.045 expected).

So the 2000–2009 data are consistent with the ephemeris but do not independently confirm it ([`results/archival.txt`](results/archival.txt); scripts and hashes in [`archival/`](archival/)).

### What remains open

- **Masses and the exact eccentricity.** Radial velocities would give dynamical masses and pin down e and ω. Gaia DR4, with epoch radial velocities from 2014 to 2020, is expected in December 2026 and should provide epoch radial velocities for a star this bright (G = 8.7).
- **The Gaia DR3 orbit.** The DR3 SB2 solution (P = 8.5714 d, e = 0.873, K₁ ≈ K₂ ≈ 77 km/s) is inconsistent with the eclipses in both period and eccentricity. It is most likely an alias. A hierarchical triple is not excluded.

## Novelty

As of 3 December 2026 (UTC), HD 42730 is **not listed as an eclipsing or variable star** in any of the following ([`results/catalog_checks.txt`](results/catalog_checks.txt), 60″ cone):

- AAVSO VSX
- Gaia DR3 variability classifications and Gaia DR3 eclipsing binaries
- the TESS Eclipsing Binary catalog for sectors 1–26 (Prša et al. 2022)
- the TESS Ten Thousand eclipsing-binary catalog (Kostov et al. 2025, new and known EB tables)
- the ASAS-SN, ZTF and ATLAS variable-star catalogs
- the ExoFOP-TESS TOI and CTOI lists

SIMBAD classifies it only as a spectroscopic binary ("SB*"). SIMBAD's bibliography for HD 42730 shows 23 entries. The titles of the 22 that have DOIs were checked through Crossref, and none of them concerns eclipses or photometric variability.

**Prior automated detections.** The SPOC pipeline did flag the dips as threshold-crossing events. Its Data Validation reports are on MAST and are summarized in [`results/spoc_tce.txt`](results/spoc_tce.txt). The fitted periods were 739.52 d (= 18 × 41.0844 d), 9.84 d and 10.75 d, each with a "planet radius" of about 120 R⊕. They were never promoted to TOIs or published. The sector 1–82 neural-network search for the TESS Ten Thousand catalog flagged a 14.9-mag neighbour 58″ away (TIC 37500942, in its unvetted list). That neighbour's light curve shares pixels with HD 42730.

**What is new here:**
- the identification of HD 42730 as an eclipsing binary;
- the correct 41.0844-day recurrence period and ephemeris, from five eclipses;
- the demonstration that the eclipses come from this star;
- the limits on shorter periods and on a second eclipse.

The novelty claim is bounded by the searches listed above.

## How to reproduce

Requires Python 3.10+ with NumPy, SciPy, Astropy and Matplotlib, plus `curl`.

```sh
cd hd-42730-eclipsing-binary
sh fetch_data.sh                 # downloads 6 SPOC light curves (12 MB) from MAST, checks SHA-256
python3 analyze.py               # eclipse times, ephemeris, alias test, secondary search, centroids, figures
python3 check_catalogs.py        # live catalog queries (results change as catalogs are updated)
python3 check_spoc_tce.py        # SPOC DV threshold-crossing-event parameters from MAST
python3 twin_model.py            # physical two-star eclipse model and orbit tests
sh archival/fetch_archival.sh && cd archival && python3 asas_test.py asas3.txt 4 && python3 wasp_check.py wasp1.csv
```

The data are the SPOC PDCSAP light curves for sectors 6, 33, 87, 98, 107 and 108, listed with their SHA-256 hashes in [`data_sha256.txt`](data_sha256.txt). Only cadences with QUALITY = 0 are used.

- **Eclipse times** come from a least-squares fit of a common trapezoid shape, with a separate mid-time for each eclipse and a local linear baseline.
- **The ephemeris** is a weighted linear fit, with uncertainties scaled by √(χ²/dof) = 2.03.

**Verification run.** A fresh `fetch_data.sh` re-downloaded identical files: all six hashes matched. Re-running `analyze.py` reproduced every file in `results/` byte for byte. Tool versions: Python 3.13.18, NumPy 2.5.3, SciPy 1.18.1, Astropy 8.0.3, Matplotlib 3.11.2.

[`discovery-search/`](discovery-search/) documents how the star was found: a blind search of sector-108 light curves.

## Credit and AI disclosure

Claude (Anthropic, Claude Opus 5.5), working as an agent directed by [Aafi Khan Malek](https://github.com/Aafimalek), did the following:
- chose the field;
- wrote and ran the TESS search;
- found the eclipses;
- wrote the analysis and catalog-check code;
- drafted this README.

The data come from the NASA TESS mission (SPOC pipeline, MAST). The catalogs are served by CDS VizieR and SIMBAD (CfA mirrors) and ExoFOP-TESS.

## Hashes

SHA-256 of every file in this folder (except the downloaded `data/`) is in [`SHA256SUMS`](SHA256SUMS).
