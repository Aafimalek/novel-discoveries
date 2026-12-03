# Candidate precovery of 2023 PZ4 in DECam images

**Status.** Reproducible image measurements. Candidate identification and orbit improvement remain to be independently confirmed.

The Minor Planet Center snapshot lists 21 observations of 2023 PZ4, from 2023-08-13 08:27:15 UTC to 2025-07-29 09:05:12 UTC. The earliest candidate appears in a DECam image on **2022-09-15 at 04:37:31.280 UTC**, **332.16 days earlier**. Its inclusion would extend the observation span from 716.03 to 1,048.19 days. This is a prediction about the span conditional on acceptance of that candidate. The independent orbit-fit note below compares the formal orbital uncertainties with and without this source. [MPC observations API](https://docs.minorplanetcenter.net/tutorials/notebooks/mpc_tutorial_api_observations/)

| UTC date | Band | Approximate S/N at predicted position | Fitted offset from Horizons | Static reference S/N at fitted position |
| --- | --- | ---: | ---: | ---: |
| 2022-09-15 | i | 5.76 | 0.34″ | 0.93 |
| 2023-05-20 | z | 3.38 | 0.31″ | 0.23 |
| 2023-06-15 | r | 5.52 | 0.34″ | −0.94 |
| 2023-06-19 | g | 1.27 | 0.62″ | — |
| 2023-07-16 | g | 8.48 | 0.15″ | — |
| 2023-07-28 05:11 | z | 6.15 | 0.04″ | — |
| 2023-07-28 05:22 | z | 6.23 | 0.25″ | — |

The September and June sources are at very different sky positions. In the same-filter Legacy Survey DR10 reference images, there is no similarly strong signal at either fitted position. The July 28 fitted centroids differ by 0.78″ over 658.10 seconds, compared with a predicted 0.58″ displacement. The motion vectors differ by about 0.22″. These measurements support associating the multi-epoch detections with one moving body. DR10 has no usable coverage in the July stamps. The May source is supplemental, and the June 19 source is too weak to use. [Legacy Surveys DR10](https://www.legacysurvey.org/dr10/description/)

The earliest exposure is `c4d_220915_043646_ooi_i_v1.fits.fz`, CCD 34, with an extracted centroid of RA 306.5533445°, Dec −11.9209885°. A separate registration check excluded the candidate and matched four nearby stationary sources to the DR10 image. Their median detector-to-reference offset was 0.079″ and their median residual after removal of that shift was 0.063″. The June 15 comparison matched two sources, giving a 0.071″ median shift. These checks support the header astrometry locally but do not establish a full solution or its uncertainty. The search did not exhaust the public image archives.

## Methods and replay

CADC returned 40 records for 2023 PZ4 from 2020-01-01 through 2023-08-12. Ten distinct calibrated DECam science products were examined. Seven yielded a detector covering the predicted point and three remained unusable in this run. JPL Horizons supplied Cerro Tololo-DECam topocentric coordinates and formal uncertainties at each archive exposure midpoint. Its orbit solution JPL #2 was based on 19 observations from 2023–2025. The science image WCS converts the predictions to pixels. The first screen estimates local aperture noise from off-target apertures. The follow-up fits a Gaussian with width fixed to the header seeing, estimates local noise from the smoothed image, and lets the centroid move in a four-pixel box around the prediction. The statistics are approximate local detection scores and the search selected this target after checking archive coverage. A CFHT pilot on already cataloged observations of 2017 OF201 was inconclusive with the header WCS. [CADC solar-system image search](https://www.cadc-ccda.hia-iha.nrc-cnrc.gc.ca/en/ssois/apidoc.html) · [JPL Horizons](https://ssd-api.jpl.nasa.gov/doc/horizons.html) · [NOIRLab archive](https://docs.astropy.org/projects/astroquery/en/stable/noirlab/noirlab.html)

Python 3.13.17 with Astropy 8.0.3, SciPy 1.18.1, NumPy 2.5.5, Requests 2.34.2, and Matplotlib 3.11.2. Run from this directory. The manifest records the archive URLs and SHA-256 for each used FITS input. The table uses the saved MPC and Horizons responses. Those services can update independently of this snapshot.

```powershell
python fetch_pz4_replay_inputs.py .
python screen_tno_cutouts.py . pz4-image-screen.json
python measure_pz4_sources.py .
python check_pz4_star_registration.py .
python plot_pz4_precovery.py . 2023-PZ4-candidate-images.png
```

The image fit printed `PSF S/N 5.76, fit offset 0.34 arcsec` for September 2022 and `PSF S/N 5.52, fit offset 0.34 arcsec` for June 2023. The input list includes images used in the positive measurements and static checks. The original screen also records why three unusable products were omitted. The linked orbit notes report the catalog-only and archival fits. A confirmed result would most naturally be an MPC astrometry contribution. A research note would be stronger if it documents what the extra apparition changes about the orbit. [MPC archival astrometry guidance](https://docs.minorplanetcenter.net/mpc-ops-docs/astrometry/reporting-observations/)

OpenAI Codex screened the archive, measured the images, checked the public reference stacks, and drafted this note.

The [independent orbit-fit research note](paper/september-2022-precovery.md) gives the revised September astrometry, orbit with and without the point, sensitivity tests, and replay instructions.

The [2019 archival follow-up](archive-2019/README.md) reports three earlier candidates and checks their orbit prediction against the withheld September 2022 position.

[Independent Pan-STARRS warp check](archive-ps1/README.md) reports the result on 52 older cutouts at frozen orbit predictions.

The [ZTF follow-up](archive-ztf/README.md) reports a separate 2022 search. Fifty-four usable difference images produced no repeatable detection along the frozen orbit. The archive search returned zero ZTF exposures covering the predicted track on 15 September UTC.
