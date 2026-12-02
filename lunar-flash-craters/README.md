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

We also tested the 19 April 2017 product M1247257683LC, taken 49 days after the flash. Archive footprints overlap both nominal locations. The archive incidence angle is 89.3° and the frame failed the same terrain registration criterion of at least 20 inliers. It supplies no usable brightness measurement in this analysis.

The panels show both locations on the common grid. Display limits are set separately for each grayscale crop. The last column shows the smaller of the two locally median-normalized late-image ratios against March 2012.

![Two repeat-brightening candidates and their pre-flash comparisons](two-location-review.png)

## Replay

Verified with CPython 3.13.17 and the versions in `requirements.txt`. The public inputs use about 2.4 GB. Run from this directory.

```sh
python -m pip install -r requirements.txt
python fetch_inputs.py inputs inputs.json
python register_nac_local.py inputs five-image-registration.replay.json --additional-before
python search_registered_change.py five-image-registration.replay.npz inputs/september-2013-control.gif registered-search.replay.json
python check_top_locations.py five-image-registration.replay.npz registered-search.replay.json local-feature-checks.replay.json
python check_early_after.py inputs neliota-002-ode.json five-image-registration.replay.npz registered-search.replay.json april-2017-registration.replay.json
python render_review.py five-image-registration.replay.npz registered-search.replay.json two-location-review.replay.png 0 2
python verify_results.py
```

The raw image and label checksums are in `inputs.json`. ODE search replies are archived alongside the results. Compare the replay JSON files with their saved counterparts. Registration and photometry can differ slightly across OpenCV builds. The local verifier checks the saved artifact hashes, registration diagnostics, benchmark contrast, and candidate calculations.

OpenAI Codex assisted with archive retrieval, registration, measurement, verification and drafting under Aafimalek's direction.
