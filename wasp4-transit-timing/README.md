# Out-of-sample transit timing of WASP-4 b

**Status: reproducible computation for the timing forecast. Inconclusive for the physical cause.** The published light-travel-time and orbital-decay ephemerides both predict the 2026 TESS transit times to 38–41 seconds RMS, with less than 0.53 seconds difference between their RMS errors at either cadence.

## Measurements

We used the public SPOC light curves for TIC 402026209 and measured individual mid-transit times in BJD(TDB). We used only quality-zero cadences with finite flux and errors, and required out-of-transit baseline coverage on either side. The model integrates a quadratic limb-darkened transit profile over the actual cadence. A fit to the five archival 120-second sectors through Sector 96 sets the shared transit geometry. Each transit has its own fitted midpoint, depth scale and linear baseline. The new Sectors 103, 105 and 106 supplied 42 acceptable 120-second and 43 acceptable 20-second measurements. [TESS products](https://heasarc.gsfc.nasa.gov/docs/tess/data-products.html) · [MAST archive](https://archive.stsci.edu/missions-and-data/tess)

As an external numerical check, we recovered all 15 published Sector 96 times with differences of 9.51 seconds RMS at 120-second cadence and 20.31 seconds at 20-second cadence. Sector 96 was available during model training. On 42 matched 2026 events, the median absolute change between cadence products was 14.04 seconds. They are observations from the same instrument. Refitting the profile with a second fixed pair of limb-darkening coefficients shifted the median absolute 2026 timing by 1.17 and 1.39 seconds at the respective cadences. This sensitivity check covers that specific pair of coefficients. The pilot's 19.8-second sensitivity came from changing a different assumption, its fixed transit duration. [Winn & Stefánsson, Table 3](https://doi.org/10.3847/PSJ/ae21db)

## Forecast comparison

| Forecast | 42 transits at 120 s, RMS error | 43 transits at 20 s, RMS error |
| --- | ---: | ---: |
| TESS-only constant period | 37.44 s | 39.83 s |
| TESS-only quadratic | 40.29 s | 42.82 s |
| Published light-travel-time model | 37.60 s | 39.99 s |
| Published orbital-decay ephemeris | 38.04 s | 40.51 s |

The TESS-only fits use the same 78 older 120-second midpoints with a 25-second minimum formal uncertainty. We evaluated both published ephemerides with their printed parameters and no fit to the 2026 sectors. The light-time model uses Equations 10 and 14 and the version-of-record Table 1, with the polynomial time measured in Julian years from BJD(TDB) 2457000. The quadratic timing law uses Equation 3 of Baştürk et al. Across the 15 external Sector 96 timestamps, these ephemerides give residual RMS values of 26.78 and 26.03 seconds respectively. [Winn & Stefánsson, light-travel time](https://doi.org/10.3847/PSJ/ae21db) · [Baştürk et al., orbital decay](https://doi.org/10.1093/mnras/staf1009)

The local constant-period fit narrowly leads on both cadences. The two published point forecasts are separated by a median of 1.85 seconds and a maximum of 3.12 seconds over the 42 events at 120-second cadence. These are fixed point forecasts without propagated ephemeris uncertainty. Three sectors of new transit photometry do not measure the stellar radial-velocity drift or determine its contribution to the apparent period change.

## November 2026 radial-velocity follow-up

Harre, Nielsen & Smith published 15 new usable HARPS radial velocities from 2024–2025 across four nights in Table 3 of their November 2026 paper, accepted by *Astronomy & Astrophysics*. Their full joint analysis of radial velocities and transit times favored the outer companion's light-travel-time effect without an additional tidal-decay term. They reported a difference of about 10 in BIC and 6 in log evidence, and a decay rate consistent with zero at one standard deviation. The companion's roughly 29-year period and 9.3 Jupiter-mass minimum mass are their estimates. Their Gaia section uses simulated observations. [Harre et al. 2026, Sections 2 and 4](https://arxiv.org/html/2611.16782v1)

**Check of the newly published measurements.** We removed the 1.338-day stellar reflex signal with the frozen Winn & Stefánsson period, phase and semi-amplitude. The remainder was averaged within each observing night. The first-to-last change was −10.13 m/s over roughly one year. The older rounded light-time polynomial predicted +17.84 m/s over those same endpoints. Adding a 14 m/s floor per night gives a fitted local drift of −10.0 ± 16.1 m/s per year and chi-square of 2.99 for a flat baseline versus 5.75 for the older fixed light-time velocity shape, with one fitted offset each. A 14 m/s floor is a sensitivity assumption comparable to the published HARPS20 jitter scale used in the RV-only fit. The four nights alone yield a weak comparison and are a small subset of the data in the updated joint fit.

**Check on the 2026 TESS reserve.** We reconstructed the timing shape from the new paper's Equation 1 and rounded Table 2 values. We tested both Equation 3 as printed and the phase obtained by converting the stated inferior-conjunction time to periastron for an edge-on orbit. For each shape we fit the reference offset and linear period correction using only the 78 older TESS times. With the literal phase, the held-out RMS was 36.95 s at 120 s cadence and 39.19 s at 20 s cadence. Adding free quadratic curvature on the older data increased the held-out RMS to 39.31 s and 41.82 s. The conjunction-phase reading gave 38.72 s and 41.20 s without additional curvature, and 39.30 s and 41.80 s with it. These comparisons hold the outer orbital shape fixed and use published marginal summaries. The full posterior and the intrinsic decay rate are outside this calculation.

To replay the published-table extraction and timing-shape check from this directory:

```sh
python fetch_inputs.py inputs harps-inputs.json
python check_new_harps.py inputs/harre-2026-v1.html new-harps-results.replay.json
python check_joint_timing_shape.py limb-darkened-results.json joint-shape-results.replay.json
```

## Conditional decay and the Gaia DR4 test

Across all 120 transit times at 120-second cadence, adding a free quadratic term after subtracting the fixed published light-time trajectory gave an apparent period derivative of −3.77 ± 5.23 ms/yr for the printed phase, and +2.92 ± 5.23 ms/yr for the conjunction-phase reading. Both are consistent with zero under this fixed-shape fit. Dropping one entire sector moved the estimates substantially, including sign changes. The errors are formal fit errors and omit outer-orbit posterior uncertainty. [Harre et al. 2026](https://arxiv.org/html/2611.16782v1)

The NASA archive distance of 267.206 pc and the published outer-orbit radial-velocity parameters imply a **minimum stellar reflex semimajor axis of 0.339 milliarcseconds**. Sampling uniformly across the Gaia DR4 window and removing position and proper motion leaves RMS excursions of roughly 0.005–0.035 milliarcseconds for the tested phases and inclinations. This calculation is a scale estimate. It uses no Gaia epochs, scanning law or parallax fit. [NASA Exoplanet Archive](https://exoplanetarchive.ipac.caltech.edu/overview/WASP-4)

```sh
python check_decay_and_gaia_scale.py limb-darkened-results.json wasp4-exoplanet-archive-parallax.csv decay-gaia-scale.replay.json
python verify_results.py
```

### Gaia DR4 catalog cross-check

We retrieved the newly released Gaia DR4 catalog on 2 December 2026 from ESA's bulk archive. Source `6535499658122055552` agrees with the SIMBAD identification and with its J2000 position within 0.002 arcseconds after correction for proper motion. The DR4 row gives parallax **3.63417 ± 0.00611 mas** (catalog formal error), RUWE **0.991**, zero reported excess noise and **1,018 good along-scan measurements** with 116 matched field-of-view transits. No entry with this source ID appears in either `NssAccelerationAstro` or `NssTwoBodyOrbit`. We searched the complete `B11` partition of each table. [GaiaSource columns](https://gaia.aip.de/metadata/gaiadr4/gaia_source/) · [ESA bulk archive](https://cdn.gea.esac.esa.int/Gaia/gdr4/) · [SIMBAD source](https://simbad.cds.unistra.fr/simbad/sim-id?Ident=WASP-4)

Using the DR4 parallax directly, the inverse parallax is about 275.17 pc and the radial-velocity-based minimum angular reflex axis becomes **0.329 mas**. This scale is about 3% smaller than the one based on the NASA archive distance. The catalog goodness of fit and lack of a published acceleration or two-body solution leave a long-period companion possible. Directly testing the predicted wobble requires the individual observations with their scan angles and uncertainties. The DR4 `AllSourceFlags` entry sets `has_epoch_astrometry=true` and `non_single_star=0` for this exact source. This confirms that the release includes an epoch product for WASP-4. The documented ESA `EPOCH_ASTROMETRY` request with `DATA_STRUCTURE=DATAMODEL_GAIA` timed out in both VOTable and FITS attempts. An AIP DataLink request with the DR4 designation returned an empty links table. The catalog flags establish availability in the release. Direct retrieval of the individual measurements remains open. [Gaia DR4 epoch astrometry](https://gaia.aip.de/metadata/gaiadr4/epoch_astrometry/) · [Gaia DR4 source flags](https://gaia.aip.de/metadata/gaiadr4/all_source_flags/) · [ESA retrieval tutorial](https://github.com/esa/gaia-jupyter-notebooks/blob/main/data-release-4-tutorials/Gaia-DR4_Epoch_Astrometry.ipynb)

```sh
python -m pip install pyarrow==22.0.0
python fetch_inputs.py inputs gaia-dr4-inputs.json
python extract_gaia_dr4.py gaia-dr4-inputs.json inputs gaia-dr4-summary.replay.json
python verify_results.py
```

We also ran the ESA tutorial's `Gaia.load_data` call for source `6535499658122055552`, release `Gaia DR4`, retrieval type `EPOCH_ASTROMETRY` and data structure `DATAMODEL_GAIA`. Its POST request reached the archive connection and timed out while waiting for the response. The separate AIP DataLink lookup returned HTTP 200 with a [valid VOTable containing zero rows](gaia-aip-datalink-response.vot). AIP's current instructions serve the epoch table through its Data Delivery Service. Scripted delivery requires an AIP API token and a TAP job containing `source_id`. [AIP data delivery instructions](https://gaia.aip.de/files/cms/services/data-delivery-service/)

The four bulk archive files total approximately 354 MB. The extractor checks their sizes and SHA-256 hashes. We used data from ESA's Gaia mission, processed by the Gaia Data Processing and Analysis Consortium (DPAC), with funding from national institutions, particularly Gaia Multilateral Agreement participants. [Gaia](https://www.cosmos.esa.int/gaia) · [DPAC](https://www.cosmos.esa.int/web/gaia/dpac/consortium)

## Replay

Verified with CPython 3.13.17 and the package versions in `requirements.txt`. Run from this directory.

```sh
python -m pip install -r requirements.txt
python fetch_inputs.py inputs fits-manifest.json fast-fits-manifest.json
python measure_wasp4_transits.py inputs wasp4-timing-pilot.replay.json
python fit_limb_darkened.py inputs limb-darkened-results.replay.json --pilot wasp4-timing-pilot.replay.json
python score_published_forecasts.py limb-darkened-results.replay.json published-forecast-results.replay.json
python verify_results.py
```

Compare the replay JSONs with their saved equivalents. Depending on the BLAS library, floating-point quantities may differ slightly. The verifier uses the Python standard library to check file hashes and aggregate the saved rows independently.

The light-time paper PDF has SHA-256 `5fa657b78fb96924c50fffdb06ea07d23985a4edf01e08c8d684e3cb5aad825c`. The orbital-decay paper PDF has SHA-256 `1c23eaf7fb0c616573f1801f0be27cc72f7fbe586be3f4432f26d10ea4fa3554`. [Light-time paper PDF](https://pure.uva.nl/ws/files/297612497/Orbital_Decay_Candidates_Reconsidered.pdf) · [Orbital-decay paper PDF](https://eprints.whiterose.ac.uk/id/eprint/227983/8/staf1009.pdf)

OpenAI Codex assisted with archive retrieval, numerical fitting, verification and drafting under Aafimalek's direction.
