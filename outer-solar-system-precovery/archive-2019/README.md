# Earlier archival search for 2023 PZ4

Three archival DECam detections in 2019 strengthen the association of the September 2022 source with 2023 PZ4. Each 2019 detection is faint and has a different position on the sky. The candidate astrometry is available for independent review.

## Image search and measurements

A CADC search returned six distinct calibrated DECam exposures in 2019. Three covered their predicted position with usable detector pixels. Within the three-sigma sky ellipse from the catalog-only orbit, we located candidate peaks in matched-filter maps on a 0.4″ grid. We then used a local empirical point spread function, an affine plate fit to surrounding Pan-STARRS stars, and the DECam image quality extension. The 2019 astrometry used 0.30″ per coordinate as a conservative fit weight. The source positions and exposure midpoint are in [the astrometry file](decam-2019-candidate-astrometry.json). Candidate selection used the 2019 images and catalog orbit, with the September 2022 measurement withheld from the search and refit.

| Candidate date, UTC | Filter | PSF S/N | Static reference score at source | Under leave-one-night-out prediction |
| --- | --- | ---: | ---: | ---: |
| 2019-06-03 | g | 4.86 | −0.29 | 0.069″ |
| 2019-06-09 | g | 4.99 | +0.65 | 0.131″ |
| 2019-10-01 | i | 4.39 | −0.24 | 0.308″ |

The matched DECam quality mask had no flags within five pixels of any fitted centroid (81 pixels per exposure). Same-filter Pan-STARRS static stacks showed no significant point-source signal at the three fitted locations. The plate solution used 21, 30, and 47 matched stars, with leave-one-star-out RMS of about 0.075″, 0.061″, and 0.057″. Each astrometric time comes from the FITS exposure start plus half the exposure duration. The S/N values describe fits at selected peaks and do not measure survey-wide false-alarm probability.

![DECam detections and same-filter Pan-STARRS reference stamps](2019-DECam-candidates.png)

The panels are lightly smoothed for display. The blue circles are centered on the predictions, with display radii chosen for visibility.

## Orbit check

We refit the Newtonian orbit from 21 archived MPC observations and the three 2019 positions. The September 2022 measurement was never given to the fitter. It was **0.172″** from this prediction versus **0.403″** from the catalog-only solution. Omitting each 2019 night in turn gave residuals of 0.069″ to 0.308″ on the omitted source. That check measures consistency among selected candidates and the catalog. The formal semimajor-axis uncertainty fell from 0.0197 to 0.00271 au under the fitted error model. All four archival candidates still require independent review. The earliest 2019 point would add **1,532 days** and extend the arc from **716 to 2,248 days** if accepted.

A separate fixed-position test used the same 30-star plate, empirical PSF, pixel aperture and 116 local blank-sky stamps at both September predictions. The forced September S/N rose from **2.96** for the catalog-only prediction to **3.80** for the prediction using the 2019 candidates. Neither measurement searched or refit the centroid. Both measurements use the same single 2022 image. [Recorded fixed-position fluxes](decam-2019-september-forced-flux.json)

We also checked the August–November 2022 exposure list directly with NOIRLab. Two October 26 pointings fell within 1.15° of the computed position. Inspecting neighboring detector HDUs showed the earlier pointing missed the silicon. The later pointing has no matching image detector in the position query. We found no second usable exposure of the September 2022 position in that search. Earlier Subaru/HSC archive metadata provide additional leads in 2014 and 2015. The calibrated images require an HSCLA account and were excluded from the pixel analysis. [CADC Solar System Image Search](https://www.cadc-ccda.hia-iha.nrc-cnrc.gc.ca/en/ssois/documentation.html) · [NOIRLab archive API](https://docs.astropy.org/projects/astroquery/en/stable/noirlab/noirlab.html) · [Pan-STARRS on MAST](https://archive.stsci.edu/missions-and-data/pan-starrs) · [Subaru HSCLA access](https://hscla.mtk.nao.ac.jp/doc/data-access/)

## Replay

Run from the parent project directory using the Python dependencies listed in the [September 2022 note](../paper/september-2022-precovery.md). The archive lists are saved here. The FITS download scripts check the pinned files against SHA-256. The optional live archive searches can return updated metadata. Replay into scratch copies of the JSON files when checking the published SHA-256 manifest.

```powershell
python fetch_pz4_replay_inputs.py .
python fetch_pz4_replay_inputs.py orbit-inputs
python fetch_pz4_replay_inputs.py archive-2019
python score_pz4_2019.py mpc-2023-PZ4.json orbit-inputs archive-2019/decam-2019-manifest.json archive-2019 archive-2019/decam-2019-screen.json
python remeasure_pz4_2019.py archive-2019
python fit_pz4_2019_crosscheck.py orbit-inputs mpc-2023-PZ4.json archive-2019/decam-2019-candidate-astrometry.json september-astrometry-final.json archive-2019/decam-2019-orbit-crosscheck.json
python plot_pz4_2019.py archive-2019 archive-2019/2019-DECam-candidates.png
python check_pz4_withheld_flux.py archive-2019/decam-2019-orbit-crosscheck.json pz4-c4d_220915_043646_ooi_i_v1-neighbor.fits orbit-inputs/september-dr10-wide.fits archive-2019/decam-2019-september-forced-flux.json
python verify_pz4_2019.py
```

The [orbit cross-check](decam-2019-orbit-crosscheck.json) retains model elements, residuals and uncertainties for both fits, plus the leave-one-night-out forecasts. The underlying calibrated images and astrometric reference stacks remain with NOIRLab and MAST.

OpenAI Codex gathered the inputs, wrote and ran the analysis and verification, and drafted this report.

## Test using two withheld images

To test the pixel signal without fitting the October or September centroid, we used the catalog-plus-June-only orbit to predict both the October 2019 and September 2022 positions. The two epochs used the same empirical-PSF procedure, each with its own plate solution and local noise scale. Every control path shifted both predictions by the same fixed sky offset. A 2″ grid from 6″ to 34″ yielded 826 pairs free of flagged or nonfinite pixels in both frames. The fixed target scored 4.37 and 4.08 in units of local robust scatter.

**15 of 826** controls equaled or exceeded the two-image mean score, while **0 of 826** reached the target score in both frames. Bright neighbors can drive a control mean, so we report both comparisons. Controls share nearby sky and were chosen around a system first identified in a retrospective archive search. The ranks measure local background behavior and do not give a survey-wide false-alarm probability or confer catalog acceptance.

From the parent directory, after replaying the downloads above:

```powershell
python test_pz4_heldout_pair.py archive-2019/decam-2019-orbit-crosscheck.json archive-2019/pz4-two-withheld-epochs.json --october archive-2019/pz4-c4d_191001_005820_ooi_i_v1-hdu23.fits archive-2019/c4d_191001_005820-ps1.fits archive-2019/c4d_191001_005820-mask.fits --september pz4-c4d_220915_043646_ooi_i_v1-neighbor.fits orbit-inputs/september-dr10-wide.fits orbit-inputs/september-dq.fits
python verify_pz4_heldout_pair.py
```

## Forecast check on the 2025 catalog season

A fresh MPC lookup returned the same 21 ADES observations, byte-for-byte. We trained on only the eight catalog observations from 2023–2024 and withheld all 13 published positions on six 2025 nights from each refit.

| Archival positions allowed into the fit | 2025 RMS sky offset |
| --- | ---: |
| None | 2.501″ |
| September 2022 only | 0.696″ |
| Three 2019 candidates only | 0.379″ |
| All four archival candidates | 0.274″ |

Each setting uses the same Newtonian dynamics and paper weighting. The 2025 points were available to the original candidate selection, so this is a retrospective forecast check, with 2025 excluded from each new fit. The improvement supports the trajectory and leaves independent image identification open. [MPC observations API](https://docs.minorplanetcenter.net/tutorials/notebooks/mpc_tutorial_api_observations/)

```powershell
python test_catalog_season_holdout.py orbit-inputs mpc-2023-PZ4.json mpc-2023-PZ4.json archive-2019/decam-2019-candidate-astrometry.json september-astrometry-final.json pz4-2025-holdout.replay.json
python verify_pz4_2025_holdout.py
```

## Gaia-calibrated check of the four DECam images

We remeasured the four sources on the same calibrated DECam images using field stars from the Gaia DR4 bulk archive. The star selection used 14.5–20 G magnitude, RUWE below 1.4, and catalog parallaxes within 5 mas of zero. Gaia proper motions were propagated linearly to each image date from the catalog reference epoch. The candidate neighborhood was excluded from the star registration. The affine plate and empirical PSF were recomputed with the Gaia star matches. The prior reductions use Legacy Surveys or Pan-STARRS reference imagery. [Gaia DR4 source catalog](https://gaia.aip.de/metadata/gaiadr4/gaia_source/)

| Epoch | Reference stars | Plate cross-validation RMS per axis | Shift from previous centroid | Local PSF S/N |
| --- | ---: | ---: | ---: | ---: |
| 2019-06-03 | 12 | 0.044″ | 0.229″ | 4.52 |
| 2019-06-09 | 13 | 0.042″ | 0.247″ | 5.09 |
| 2019-10-01 | 16 | 0.064″ | 0.290″ | 4.44 |
| 2022-09-15 | 11 | 0.028″ | 0.024″ | 4.10 |

The data-quality masks had zero flagged pixels in the radius-five aperture around each new centroid. We retained the earlier conservative orbital weights and refit from the 21 MPC positions and the three Gaia-calibrated 2019 candidates. The prediction missed the Gaia-calibrated September centroid by **0.108″**, down from **0.383″** with the catalog alone. Dropping each 2019 night in turn gave a 0.048″ to 0.155″ error on its omitted position. A fresh MPC query again returned the same 21 records byte-for-byte. This is a repeat measurement on the original pixels using independent field-star coordinates. The September signal still comes from one exposure, and the candidates await independent identification.

Run from this project's parent directory using the earlier image and orbit replays above. Install `pyarrow==22.0.0` for the separate Gaia shard reader. The four raw shards total about 795 MB. The replay checks the size and SHA-256 of each shard and all four science and data-quality products.

```powershell
New-Item -ItemType Directory -Force gaia-inputs | Out-Null
Get-Content archive-2019/gaia-dr4-pz4-manifest.json -Raw | ConvertFrom-Json | ForEach-Object { curl.exe -fLSs $_.url -o "gaia-inputs/$($_.file)" }
python recheck_pz4_gaia_plate.py archive-2019/gaia-dr4-pz4-manifest.json gaia-inputs archive-2019/decam-2019-candidate-astrometry.json archive-2019/decam-2019-manifest.json archive-2019/decam-2019-validation-manifest.json archive-2019 september-astrometry-final.json pz4-c4d_220915_043646_ooi_i_v1-neighbor.fits orbit-inputs/september-dq.fits gaia-plate.replay.json
python -c "import json,pathlib; r=json.loads(pathlib.Path('gaia-plate.replay.json').read_bytes()); [pathlib.Path(f'gaia-{k}.replay.json').write_text(json.dumps(r[k],indent=2,sort_keys=True)+'\n',encoding='utf-8',newline='\n') for k in ('earlier','september')]"
python fit_pz4_2019_crosscheck.py orbit-inputs mpc-2023-PZ4.json gaia-earlier.replay.json gaia-september.replay.json gaia-orbit.replay.json
python verify_pz4_gaia_plate.py
```

We used observations from ESA's Gaia mission processed by the Gaia Data Processing and Analysis Consortium (DPAC), with funding from national institutions including the Gaia Multilateral Agreement participants.
