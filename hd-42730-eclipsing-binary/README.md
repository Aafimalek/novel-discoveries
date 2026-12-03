# HD 42730 is a 41-day eclipsing binary

**Field:** astronomy (stellar astrophysics, eclipsing binaries).
**Status:** reproducible computation from public NASA TESS data. Data files are pinned by SHA-256, and one command reproduces every number below. Spectroscopic follow-up is still needed to determine the orbit and the stellar masses.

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

### What remains open

- **Orbital period, 41.084 d or 82.169 d.** Either one eclipse occurs per orbit, or two practically identical eclipses each occur every 82.169 days. The two-eclipse case would need two very similar stars in a near-circular orbit. The single odd-cycle eclipse (E = 69) matches the even-cycle ones within the uncertainties, so photometry cannot tell these apart.
- **Gaia DR3 orbit.** Gaia DR3 lists HD 42730 as a double-lined spectroscopic binary with P = 8.5714 d, e = 0.873 and K₁ ≈ K₂ ≈ 77 km/s. That period cannot be the eclipsing orbit, because an 8.57-day orbit would put an eclipse in observed, flat data. The near-equal semi-amplitudes do suggest two similar stars. Either the Gaia solution is an alias of the true orbit, or the system has more than two stars. New radial velocities would settle this and give dynamical masses.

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
