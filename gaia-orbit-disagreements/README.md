# Held-out Gaia astrometry of HD 111232 and HD 175167

**Status: reproducible computation.** The orbital bend in HD 111232 improves predictions on Gaia visits that neither catalogue fit used. The published median orbit of its known outer companion gives a substantially poorer prediction of this bend. Later observations of HD 175167 distinguish two periods that fit the early data about equally well.

[Research note (PDF)](paper/gaia-orbits.pdf) · [LaTeX source](paper/gaia-orbits.tex) · [Numerical results](results.json)

## HD 111232

The Gaia DR4 catalogue gives **1,295.6 days** for an inner-orbit fit and **1,137.6 days** when it also allows acceleration. Both fits use the same 503 CCD measurements. We used that training mask and fixed the inner-orbit timing and eccentricity to the Doppler solution. On **26 whole visits absent from both catalogue fits**, a constant sky acceleration reduced RMS prediction error from **0.099 to 0.060 milliarcseconds**, a **39.4%** reduction. The improvement holds for 0.015, 0.025 and 0.050 mas common errors per visit. [Gaia source and mask extracts](data/README.md) · [Feng et al. 2022](https://arxiv.org/abs/2208.12720)

Free-period fits to all 86 AGIS-selected visits give **1,270.8 days** with the inner orbit alone and **1,162.1 days** with acceleration. The Doppler period is **1,169.1 days**. With the inner orbit fixed to that ephemeris, the fitted acceleration is **−0.116 east and −0.059 north mas/year²**. An individual-CCD fit with correlated errors within a visit gives essentially the same vector. Perspective acceleration from the measured systemic velocity is below 0.001 mas/year². [Catalog context](https://arxiv.org/abs/2209.05516) · [Doppler ephemerides](ephemerides.json)

Imposing the sky projection of Feng et al.'s published median outer orbit increases RMS error from **0.104 to 0.205 mas** across the 86 visits. Using the node 180° away gives **0.164 mas**. A diagnostic that keeps the other published elements fixed while allowing orientation and amplitude to adjust fits at **0.060 mas**, with a node of **64.3°** east of north and an amplitude **0.615** times the nominal template. The 30-day block sign bootstrap gives conditional intervals of **59.7°–69.2°** and **0.561–0.671**. The free amplitude relaxes the published radial-velocity normalization. This comparison challenges the published median prediction. The original node uncertainty is broad, and the full joint posterior requires a different test. [Published outer parameters](outer-companion.json) · [Source table](https://vizier.cfa.harvard.edu/viz-bin/VizieR?-source=J/ApJS/262/21/table3)

### Joint orbit of the outer companion

Combining **86 Gaia visits and 121 Doppler nights** gives a best fit of **42.6 years**, **17.5 Jupiter masses** and **123.1° inclination**, with a 0.90-solar-mass host. The 72.5- and 87.9-year periods from Feng and Xiao remain within **1 in chi-squared** after the other elements are refitted. A HARPS-only velocity selection shifts the best estimate to 61.2 years. The broad period profile gives no useful upper limit. [Fit and 48-point profile](data/joint-orbit.json) · [Doppler source audit](data/joint-rv/README.md)

A chronological forecast used velocities through 2018 and all Gaia visits. The three models scored **25.1, 23.7 and 27.2 m/s RMS** on the same 28 completely withheld HARPS nights. An approximate check against the Hipparcos proper-motion contrast was consistent with all three periods. [Hipparcos check](data/joint-rv/hgca-check.json)
## HD 175167

Fits to 71 Gaia DR4 visits in the DR3 date window gave RMS residuals of **0.0560 mas** for 898 days and **0.0563 mas** for 1,275.8 days. Each model could choose its own phase and four sky-projection coefficients using those visits. On 66 later visits, the short orbit gave **0.283 mas** RMS and the long orbit **0.107 mas**. The Gaia DR4 catalogue and prior ground-based work already favor the longer orbit. This split shows which data rejected the shorter period. The early time split uses reprocessed DR4 centroids. [Published period comparison](https://arxiv.org/html/2310.14568) · [Gaia DR4 catalogue extract](data/dr4-catalog.json)

## Verification

The input snapshots and results are SHA-256 pinned. A second ESA download gave identical numerical CCD inputs. Run with CPython 3.13.17 from this directory.

```sh
python -m pip install -r requirements.txt
python fit_gaia.py data gaia.replay.json
python verify_results.py --replay gaia.replay.json
```

To retrieve the original products and regenerate the figures, run the following. The verifier checks the numeric inputs and masks even if ESA regenerates FITS headers.

```sh
python acquire.py original-fits extracted-gaia
python verify_results.py --extraction extracted-gaia
python extract_catalog.py original-parquet gaia-catalog.replay.json
python make_figure.py results.json paper/gaia-holdouts.png
```

For the joint HD 111232 fit and its independent geometric replay, run the following from this directory. The fitter evaluates the likelihood profile from multiple starting orbits. The verifier solves Kepler's equation by bisection, uses explicit Euler rotations and forms a single weighted least-squares problem to recover the amplitudes. It also regenerates the velocity tables from their raw snapshots and reconstructs the held-out forecasts.

```sh
python joint_orbit.py data joint.replay.json
python verify_joint.py --results joint.replay.json
python verify_joint.py
python hgca_check.py --output hgca.replay.json
python make_joint_figure.py paper/joint-orbit.png
```
The research note uses AASTeX 7.0.1. Run `pdflatex gaia-orbits.tex` twice from `paper` to rebuild it.

OpenAI Codex assisted with archive retrieval, analysis, verification, figures and drafting under Aafi Khan Malek's direction.
