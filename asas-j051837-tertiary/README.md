# Eclipse-timing evidence for an outer companion to ASAS J051837-5803.2

**Status: reproducible computation.** Gaia DR4 measures a 984-day sky-plane wobble for the known eclipsing binary ASAS J051837-5803.2. The new result is an independent TESS timing measurement that follows the predicted orbital phase. The results support a tertiary candidate. The identity and mass of the outer body remain open. [Gaia DR4 documentation](https://gea.esac.esa.int/archive/documentation/GDR4/) · [TESS eclipsing-binary catalog entry](https://tessebs.villanova.edu/0382069435) · [Short paper](paper/asas-tertiary.pdf)

The two stars eclipse each other roughly every 5.491 days. If an outer body pulls the pair toward and away from Earth, light from the eclipses takes different amounts of time to reach us. The orbit Gaia inferred from the sideways wobble predicts when TESS should see them ahead of or behind schedule.

- A planet-search signal appeared around TIC 382069441. Four difference images made from two TESS sectors place the dimming 69–72 arcseconds from that target and 0.27–3.67 arcseconds from the known binary, TIC 382069435.
- We measured 130 primary eclipses in 34 TESS sectors across 2,630 days. The Gaia phase prediction reduces the scatter in eclipse times from 87.2 to 34.2 seconds. The model fits the timing scale to TESS and takes the period, eccentricity, and phase from Gaia.
- The Gaia model improves predictions for three of four withheld campaigns. For the final campaign, error falls from 162.7 to 44.6 seconds. For the earliest campaign, a constant period predicts better (30.1 versus 75.8 seconds).
- A separate full-frame check uses sectors 62 and 98, which were excluded from all earlier fits. In sector 98, median absolute error falls from 145.2 to 64.1 seconds across ten eclipses. Sector 62 also improves. Three aperture radii give the same direction of improvement.
- The two independent edge fits improve predictions for the final campaign. They give timing scales of 199 and 90 seconds, compared with 202 seconds for the main fit. The variation limits any mass estimate. The 280-light-second scale of Gaia's photocenter is a different observable.

The literature check used the ASAS designation, both TESS IDs, the Gaia source ID, and the Tycho alias. Parihar et al. and Prša et al. identify the inner binary. Gaia DR4 publishes the outer astrometric fit. The contribution here is the TESS eclipse-timing association, including quantitative predictions for withheld campaigns. [SIMBAD references](https://simbad.idia.ac.za/simbad/sim-id-refs?Ident=ASAS+J051837-5803.2) · [Parihar et al. (2009)](https://academic.oup.com/mnras/article/395/2/593/993386) · [Prša et al. (2022)](https://doi.org/10.3847/1538-4365/ac324a)

## Reproduce

Use Python 3.13.17 and the pinned libraries in [requirements.txt](requirements.txt). Run the following inside this folder. These calculations use no random seed. For the run reported here, OpenBLAS used one thread.

~~~sh
python -m pip install -r requirements.txt
python verify.py
python verify_ffi.py
python replay.py
python verify.py --data replay --compare-archive
python verify_ffi.py --download
~~~

The first two verifications read the pinned timing tables. The short-cadence archive replay downloads 34 SPOC light curves, two TESS target pixel files, and the Gaia orbital shard from the URLs in [archive-products.csv](data/archive-products.csv). It checks all 37 SHA-256 digests, remeasures the timings from FITS, repeats the difference imaging, and reextracts the Gaia archive row. The last command compares the regenerated values and runs the same prediction tests on them. For the separate full-frame replay, the manifest pins the science arrays and aperture centering of the two [MAST TESScut products](data/ffi-archive-products.csv). The full-frame run repeats the 200-second-cadence aperture extraction and target-direction timing correction, then checks predictions with the fitted timing parameters unchanged. Sectors 1 and 95 did not yield usable full-frame timings under the same cadence-coverage and aperture criteria. Raw archive data and replay products are ignored by Git. [MAST TESScut timing documentation](https://outerspace.stsci.edu/spaces/TESS/pages/14563420/2.0%2B-%2BData%2BProduct%2BOverview)

~~~text
Verified 37 archive inputs
trapezoid-times.csv: archived inputs reproduce all usable midpoints within 0.000 s
edge-times.csv: archived inputs reproduce all usable midpoints within 0.000 s
Verified 130 primary eclipses in 34 TESS sectors
Gaia period 983.646 d. TESS fitted light-time scale 201.8 s
2024–25 holdout RMS: 162.7 s constant period, 242.8 s period drift, 44.6 s Gaia orbit
Timing-only fixed-shape search: 948.7 d, shift 3.2 d
Sector 62: 5 held-out eclipses, median absolute error 84.7 s constant period, 27.3 s Gaia orbit
Sector 98: 10 held-out eclipses, median absolute error 145.2 s constant period, 64.1 s Gaia orbit
~~~

[results.json](data/results.json) gives the four holdout scores and timing-method sensitivity. [SHA256SUMS.txt](SHA256SUMS.txt) pins the files in this folder. The manuscript builds with AASTeX 7.0.1 and two runs of `pdflatex -halt-on-error asas-tertiary.tex` from the paper folder. It was compiled with MiKTeX pdfTeX.

TESS products are from MAST. Gaia catalogue inputs retain the Gaia data terms. [TESS data products](https://heasarc.gsfc.nasa.gov/docs/tess/data-products.html) · [Gaia data terms](https://www.cosmos.esa.int/web/gaia/data-release-terms-and-conditions)

OpenAI Codex assisted Aafi Khan Malek with the literature and archive search, numerical analysis, implementation, verification, and drafting.
