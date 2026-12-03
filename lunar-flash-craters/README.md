# Search for the 1 March 2017 NELIOTA flash crater

**Status: reproducible computation for the calibrated image search. Inconclusive for crater identification and attribution.** Two compact locations showed persistent brightening that survived local alignment and a comparison with a second image before the flash. Both remain candidates for a surface change.

## Images and registration

We searched near the reported flash center, 10.3° S, 9.7° W. We downloaded LROC Narrow Angle Camera calibrated data and PDS4 labels. The analysis uses the calibrated sample values and a nominal 1 m grid seeded from ODE footprint corners. Reciprocal SIFT tie points and robust homography fitting align later strips to the 9 March 2012 image. This local map is approximate. The centroids are suitable for locating the same crops within the pipeline. Precise selenographic positions require spacecraft camera geometry and terrain correction. [NELIOTA event table and location uncertainty](https://doi.org/10.1051/0004-6361/201936709) · [LROC archive](https://pds-geosciences.wustl.edu/missions/lro/default.htm)

| Image | Date | Role | Tie-point inliers | Median inlier residual |
| --- | --- | --- | ---: | ---: |
| M185947993RC | 2012-03-09 | Main pre-flash image | — | — |
| M183589114LC | 2012-02-11 | Independent pre-flash comparison | 62 | 1.08 pixels |
| M1300154425RC | 2018-12-22 | Earlier post-flash check | 1,705 | 1.15 pixels |
| M1402336478RC | 2022-03-19 | Primary post-flash image | 3,124 | 0.46 pixels |
| M1489079523RC | 2024-12-17 | Repeated post-flash image | 2,266 | 0.92 pixels |

The 2022 and 2024 images have Sun-azimuth differences of 11.4° and 15.9° relative to the main before image at the nominal flash center. The 2018 difference is 61.9°. The February 2012 image also had different lighting, with 38.72° archive incidence versus 15.01° in March. Registration statistics describe fit residuals on matched terrain. [LROC NAC calibration notes](https://astrogeology.usgs.gov/docs/concepts/missions/lro/lroc-nac-data/)

## Change screen and candidate review

The primary three-image intersection was 6.653 nominal km². The compact-brightening screen covered 5.376 km² after a 130-pixel margin around missing data and image edges. A difference of Gaussians applied to log reflectance ratios removed broader gradients at three scales. We ranked locations by the smaller of the two robustly normalized responses in 2022 and 2024. As a positive control, the same filter recovered the published 11 September 2013 crater in an already aligned LROC browse pair at each scale. The browse pair checks detection of a known strong signal. Its score does not supply a detection threshold or an estimate of completeness for this search. [Published 2013 control](https://lroc.im-ldi.com/images/810)

The first two locations retained compact positive changes in all three after images after subpixel translation was refined using surrounding terrain. Differences are approximate percentages in a two-pixel-radius aperture, relative to the March 2012 image and corrected by the median change in a neighboring annulus. The coordinates below are nominal grid positions in degrees.

| Rank | Latitude, longitude | February 2012 | December 2018 | March 2022 | December 2024 |
| --- | --- | ---: | ---: | ---: | ---: |
| 1 | −10.2854, −9.6873 | +1.98% | +5.84% | +6.08% | +6.81% |
| 2 | −10.2979, −9.7331 | +0.17% | +3.37% | +3.36% | +3.32% |

The brightness contrast is repeatable under the tested image comparisons. The bright cores are small and the images do not establish fresh-crater morphology. Different illumination can change the measured contrast. The primary searches share one March 2012 reference and the archive query returned only the same two February/March 2012 pre-flash images at the two nominal locations. The useful positive observations so far bracket any putative change between March 2012 and December 2018. The published flash position has an estimated uncertainty of about 0.5° and the search covers only the central overlap described above. The observations leave the cause and date of each brightening open. [NELIOTA search and location methods](https://doi.org/10.1051/0004-6361/201936709) · [Prior flash-to-crater matching](https://doi.org/10.1051/0004-6361/202555481)

We also tested the 19 April 2017 product M1247257683LC, taken 49 days after the flash. Archive footprints overlap both nominal locations. The archive incidence angle is 89.3° and the frame failed direct alignment to March 2012 under the same terrain registration criterion of at least 20 inliers. It supplies no usable brightness measurement in this analysis.

The panels show both locations on the common grid. Display limits are set separately for each grayscale crop. The last column shows the smaller of the two locally median-normalized late-image ratios against March 2012.

![Two repeat-brightening candidates and their pre-flash comparisons](two-location-review.png)

## Registration through more similar lighting

We downloaded two additional calibrated NAC strips, from September 2019 and July 2022. Both registered directly to the February 2012 before image, with 240 and 251 terrain tie-point inliers. The September 2019 strip also registered the near-terminator April 2017 image, with 447 inliers and a median residual of 0.95 grid pixels. A second path via July 2022 reached the same April 2017 frame. This let us test the candidate footprints 49 days after the flash. [LROC archive](https://pds-geosciences.wustl.edu/missions/lro/default.htm)

- **First candidate.** On both registration paths, its entire two-pixel-radius aperture falls beyond the recorded April 2017 raster. The visible strip reaches the edge of the candidate's surrounding patch.
- **Second candidate.** Its April 2017 aperture is covered on both paths. Compared with February 2012, the core is about 5% brighter at radius two pixels and 11–12% darker at radius four. Local alignment correlations are around 0.58 in the highly oblique illumination. This image does not establish a new crater at that position.
- **Lighting sensitivity.** Relative to the same February 2012 reference, both locations still brighten in the original three high-Sun post-flash frames. Both darken in the two additional post-flash frames taken under lower Sun. The first location changes by about −12.0% and −13.4% in the new frames, while the second changes by about −5.8% in each. This sign reversal makes brightness alone an unreliable discriminator of crater formation here.

**Simultaneous right-detector check.** We retrieved M1247257683RC from NASA PDS. Its label has exactly the same exposure start as the April left detector. The two calibrated strips share a narrow seam. Matching that seam in the first 6,500 detector lines gave 797 inliers with a median residual of 0.25 detector pixel. Both April alignment paths project the strongest candidate about 290 samples outside the right detector and the second about 1,302 samples outside it. The strongest candidate is also roughly two raw lines before the start of the left strip on both paths. The archived right-detector footprint independently places both nominal coordinates west of that strip. [Right-detector product and footprint](https://data.lroc.im-ldi.com/lroc/view_lroc/LRO-L-LROC-3-CDR-V1.0/M1247257683RC) · [NAC detector overlap documentation](https://ode.rsl.wustl.edu/moon/pagehelp/Content/Missions_Instruments/Lunar%20Reconnaissance%20Orbiter%20%28LRO%29/LROC/Calibrated/CDRNAC.htm)

![April 2017 coverage and later illumination across both candidates](lighting-bridge-review.png)

The ticks meet at the two candidate centers. Crops have independent display stretches, and gray marks unusable pixels. These panels use the global terrain alignment and the numerical crop checks also refine the local translation. The earliest interpretable post-flash observation for the first candidate remains December 2018. The date and origin of both features remain inconclusive.

## Wider archive coverage and shadow masking

We expanded the archive query to a 1° × 1° box centered on the flash, using footprint intersection. It returned 45 calibrated pre-flash and 80 post-flash NAC footprints. On a nominal 50 m map, at least one before-and-after pair intersects about 904 km². Under the additional lighting and viewing cuts the comparable area is 552 km². The date-only cut of one year on each side covers 136 km². No similar-lighting pair passing the 0.1 km² ranking minimum met that one-year condition. These areas use reported footprint corners rather than calibrated pixel overlap. [NASA PDS Orbital Data Explorer](https://ode.rsl.wustl.edu/moon/)

The shortest comparable pair, M1215485335RC (April 2016) and M1335404406LC (February 2020), has approximately 12.05 km² of footprint overlap south of the central search. The local calibrated-pixel search registered 53 terrain tie points and screened 5.35 km² on a 1.5 m grid. The top unmasked peaks tracked edges of moving shadows or already visible terrain features.

Discarding the lowest 20% of valid brightness separately in each image and requiring a 15 m buffer from the dark or invalid pixels left 0.786 km². All ten unmasked peak locations failed this sunlit criterion. The masked filter normalizes the Gaussian sums by the available illuminated weights. Visual review of its four highest-ranked crops found the same terrain shapes in the before-and-after frames and no clear new crater. The screened region supports a localized null result. Unsearched matched footprints, poorly illuminated terrain, and changes smaller than the image resolution remain open.

[Highest-ranked unmasked locations](outer-pair-candidates.png) · [Highest-ranked sunlit locations](outer-pair-sunlit-review.png)

```sh
python fetch_inputs.py inputs flash-region-kernels.json outer-pair-inputs.json
python rank_flash_region_pairs.py flash-region-pds-footprints.json flash-region-pair-ranking.replay.json inputs/naif0012.tls inputs/pck00011.tpc inputs/de440s.bsp
python search_matched_outer_pair.py inputs flash-region-pds-footprints.json flash-region-pair-ranking.replay.json outer-pair-shadow.replay.json
```

The footprint snapshot is pinned. Run `python fetch_flash_coverage.py scratch.json` for the live catalog, which can return different records.

### Two further calibrated pairs

The April 2016 left strip, M1215485335LC, and December 2021 right strip, M1394109545RC, have 28.09 km² of nominal footprint overlap in the search box. On the local grid, we registered 8,043 terrain tie points with a median residual of 1.07 pixels and screened 15.76 km². The illumination screen retained 1.654 km², and all ten top unmasked peaks again failed it. The four strongest retained locations show recognizable terrain in both images. No new crater is identifiable in those reviewed crops. [Unmasked comparison](wide-outer-pair-review.png) · [Sunlit comparison](wide-outer-pair-sunlit-review.png)

We also downloaded the May 2012 right strip M193017601RC and tested it against M1335404406LC from February 2020. This pair has a nominal 7.92 km² overlap and only 0.22° of nominal incidence-angle difference. It did not meet the 20-inlier registration criterion, so no pixel-level search result is available for that pair. The two localized searches leave other matched footprints and dark terrain open.

```sh
python fetch_inputs.py inputs outer-pair-inputs.json additional-outer-pair-inputs.json
python search_matched_outer_pair.py inputs flash-region-pds-footprints.json flash-region-pair-ranking.json wide-outer-pair.replay.json --pair-rank 2
python search_matched_outer_pair.py inputs flash-region-pds-footprints.json flash-region-pair-ranking.json close-lighting-pair.replay.json --pair-rank 5
```

### Extended search with May 2012 and December 2021 observations

The right strips M193017601RC and M1394109545RC have 99.23 km² of nominal overlap and 4.78° difference in nominal incidence. We tested the central local grid and four adjacent north–south offsets. Four tiles registered, giving **50.634 km²** of calibrated, screened pixels on the common 1.5 m grid. The illumination cut kept **9.139 km²**. All 40 top unmasked peaks fell outside the illuminated mask. The 16 highest ranked sunlit patches were inspected and none provided identifiable new-crater morphology. The highest-ranked northern patch has a depression in both years, with much stronger dark contrast in the finer December 2021 image. The northernmost tile failed the terrain match. These pixel areas are for this image pair, and overlap earlier searches where the frames coincide.

[Central tile](broad-pair-rank9-sunlit.png) · [5.6 km south](broad-pair-rank9--5600-sunlit.png) · [11.2 km south](broad-pair-rank9--11200-sunlit.png) · [5.6 km north](broad-pair-rank9-5600-sunlit.png)

Run after downloading `additional-outer-pair-inputs.json` as above. The replay saves a null registration for the unsuccessful tile.

```sh
for offset in -11200 -5600 0 5600 11200; do
  python search_matched_outer_pair.py inputs flash-region-pds-footprints.json flash-region-pair-ranking.json "broad-$offset.replay.json" --pair-rank 9 --north-offset-m "$offset"
done
python verify_results.py
```

### Local check of the strongest northern patch

The nominal mapped location of the top sunlit peak in the north tile is 10.23650° S, 9.49405° W. At this location, a local calibration gave 653 inliers and a median residual of 1.21 pixels on a 1 m grid for the May 2012 and December 2021 images. Comparing the aligned 81 m crops shows a dim depression with a similar shape and a small bright mark in both years. The later image resolves the shadow more clearly. This comparison does not establish a fresh depression at the selected peak.

Two earlier calibrated strips with finer native sampling, M104577112LC from August 2009 and M183589114RC from February 2012, have nominal coverage of the patch. Neither could be registered to the May 2012 grid directly or through December 2021 under the 20-inlier criterion. Their incidence angles differ substantially from the May 2012 observation. This limits independent confirmation at this exact location.

[Aligned crop comparison](north-peak-recheck.png) · [Recorded registration tests](north-peak-recheck.json)

The [expanded two-pair search](expanded-pair-review/README.md) adds seven registered tiles. A new October 2023 image is closely matched to May 2012 in Sun angle. None of the 28 reviewed brightenings showed convincing fresh-crater morphology.

```sh
python fetch_inputs.py inputs additional-outer-pair-inputs.json north-peak-inputs.json
python recheck_lunar_north_peak.py inputs flash-region-pds-footprints.json broad-pair-rank9-5600.json north-peak.replay.json --half-width-m 1600 --figure north-peak.replay.png
python verify_results.py
```

## Replay

Verified with CPython 3.13.17 and the versions in `requirements.txt`. The public inputs use about 3.5 GB including the 2017 right detector and the two additional strips. Run from this directory.

```sh
python -m pip install -r requirements.txt
python fetch_inputs.py inputs inputs.json lighting-bridge-inputs.json
python register_nac_local.py inputs five-image-registration.replay.json --additional-before
python search_registered_change.py five-image-registration.replay.npz inputs/september-2013-control.gif registered-search.replay.json
python check_top_locations.py five-image-registration.replay.npz registered-search.replay.json local-feature-checks.replay.json
python check_early_after.py inputs neliota-002-ode.json five-image-registration.replay.npz registered-search.replay.json april-2017-registration.replay.json
python render_review.py five-image-registration.replay.npz registered-search.replay.json two-location-review.replay.png 0 2
python check_lighting_bridge.py inputs neliota-002-ode.json five-image-registration.replay.npz registered-search.replay.json lighting-bridge.replay.json --figure lighting-bridge-review.replay.png
python check_companion_detector.py inputs neliota-002-ode.json lighting-bridge.replay.json registered-search.replay.json april-companion.replay.json
python verify_results.py
```

The raw image and label checksums are in `inputs.json`. ODE search replies are archived alongside the results. Compare the replay JSON files with their saved counterparts. Registration and photometry can differ slightly across OpenCV builds. The local verifier checks the saved artifact hashes, registration diagnostics, benchmark contrast, and candidate calculations.

OpenAI Codex assisted with archive retrieval, registration, measurement, verification and drafting under Aafimalek's direction.
