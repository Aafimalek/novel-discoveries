# The mass of HIP 66074 b from Gaia DR4 epoch astrometry

**Status — reproducible computation.** The first published estimate of 3–7 Jupiter masses relied on a Gaia DR3 orbit that ESA later identified as a false positive. Direct fits to **86 Gaia DR4 visits and 70 published velocities** favor an orbit near the Doppler minimum mass. The best joint fit is **0.78 Jupiter masses**, with **307.73 days** and **0.9458 eccentricity**. Gaia provides little evidence for detecting the small wobble at that best fit. The large published masses predict substantially worse positions. [Published mass analysis](https://doi.org/10.1051/0004-6361/202347329) · [ESA processing notice](https://www.cosmos.esa.int/web/gaia/dr3-known-issues)

[Research note (PDF)](paper/hip66074.pdf) · [LaTeX](paper/hip66074.tex) · [Full numerical results](results.json)

| Joint noise model | 3 Jupiter masses | 5 Jupiter masses | 7 Jupiter masses |
| --- | ---: | ---: | ---: |
| 0.05 mas common error per Gaia visit | 16.5 | 36.9 | 58.8 |
| 0.08 mas common error per Gaia visit | 10.3 | 21.0 | 36.3 |

Each entry is the increase in chi-squared from the best joint fit after refitting the remaining orbital elements. The models in the table include a quasi-periodic covariance in the HARPS-N velocities using the published median parameters. Noise sensitivity also includes a 0.03 mas Gaia error floor and a white-noise Doppler model that retains the extra HIRES datum. We used the same fixed stellar mass and parallax for all four fits. The preferred mass and model comparisons are conditional on the adopted error model and single-planet family.

On the 28 Gaia visits omitted from training, the free-mass fit gives chi-squared 8.7. The 5-Jupiter-mass fit gives 27.1 on those same visits. In the full fit, allowing a small reflex orbit improves chi-squared by just 0.63 compared with a model that fits the Doppler orbit and linear sky motion. The strength of the result is the large predicted wobble that Gaia disfavors.

## Reproduce the fit

Use CPython 3.13.17 and the pinned dependencies below. The full fit scans the spectroscopy for period aliases in 200–500 days, searches both sky-motion senses for each fixed mass, and withholds every third Gaia visit for a prediction check. The independently implemented checker solves Kepler's equation by bisection, rotates coordinates using an explicit Euler rotation and computes generalized least squares directly.

```sh
python -m pip install -r requirements.txt
python fit.py --output hip66074.replay.json
python verify.py hip66074.replay.json
python verify.py
python make_figure.py
```

Build the note with AASTeX 7.0.1 by running `pdflatex hip66074.tex` twice from `paper`. The figure script regenerates the plotted data and the numeric LaTeX macros from `results.json`.

## Inputs

- [gaia.fits](data/gaia.fits) is the epoch astrometry for source **1712614124767394816** from the [ESA DR4 DataLink query](https://gea.esac.esa.int/data-server/data?ID=1712614124767394816&RELEASE=Gaia+DR4&RETRIEVAL_TYPE=EPOCH_ASTROMETRY&DATA_STRUCTURE=DATAMODEL_GAIA&FORMAT=FITS&VALID_DATA=false). It contains the original along-scan centroids and pipeline flags. Only centroids accepted by AGIS enter the fit. Gaia data retain the [original data terms](https://www.cosmos.esa.int/web/gaia/data-release-terms-and-conditions).
- [harpsn.csv](data/harpsn.csv) transcribes the 60 velocities, uncertainties and activity values from [Sozzetti et al. 2023, Table D.1](https://openaccess.inaf.it/server/api/core/bitstreams/0c8eb13e-b59a-485a-8f61-7e4a23a759ef/content#page=9). Its listed dates are BJD UTC minus 2,400,000. The source paper is CC BY 4.0.
- [hires.tsv](data/hires.tsv) is the [CDS VizieR extract](https://vizier.cfa.harvard.edu/viz-bin/asu-tsv?-source=J/AJ/153/208/table1&Name=HIP66074&-out=Name,BJD,RV,e_RV) from [Butler et al. 2017](https://doi.org/10.3847/1538-3881/aa66ca). We follow Sozzetti et al. in dropping JD 2455042.76395 in the main analysis, and restore it in a sensitivity calculation.

The published ranges and the old Gaia orbit motivate the comparison. No elements or orbital-error estimates from the withdrawn solution enter the fit.

OpenAI Codex assisted with retrieval, analysis, verification, figures and drafting under Aafi Khan Malek's direction.
