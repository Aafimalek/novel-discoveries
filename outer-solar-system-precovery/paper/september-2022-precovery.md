# A candidate September 2022 precovery of the trans-Neptunian object 2023 PZ4

**Status.** Reproducible image reduction and orbit comparison. The measured source is consistent with 2023 PZ4 and remains a candidate identification.

## Abstract

A 90 s DECam exposure taken on 2022 September 15 contains a faint source 0.403″ from the position predicted by a new orbit fit using only 21 Minor Planet Center (MPC) measurements from 2023–2025. A plate fit to 30 nearby stellar images has 0.055″ leave-one-out RMS per coordinate. The empirical stellar profile gives a fitted signal-to-noise ratio of 3.56 on the archival exposure. Including its position reduces the formal uncertainty in the osculating semimajor axis from 0.0197 to 0.00990 au. The fitted result would extend the astrometric arc by 332.16 days if the candidate is accepted. The September identification depends on a single faint exposure, so the uncertainty reduction is conditional.

## Astrometry from image pixels

The public exposure `c4d_220915_043646_ooi_i_v1.fits.fz` is a Blanco/DECam `i`-band image from MPC station W84. The detector is CCD 34 (N3). Mid-exposure time from the header is **2022-09-15 04:37:31.280 UTC**. The remeasured position is **RA 306.55335198°, Dec −11.92100094°** on the local astrometric system of the Legacy Surveys DR10 image (ICRS). The corresponding detector coordinates in one-based FITS indexing are (165.980, 3622.897).

The image remeasurement started from the independently fitted catalog-only prediction, without using the first screen's measured source centroid. An affine correction to the header WCS used mutual nearest-neighbor matches to stellar images in a 501 px same-band DR10 cutout. The candidate region was excluded from the calibration. The local correction was 0.054″ and leave-one-out RMS was 0.055″ per coordinate. The detector quality map has zero-valued flags for all 81 pixels within five pixels of the fitted source. The empirical point-spread function used the median of normalized stellar cutouts. A model forced to the catalog-only prediction gives a local signal-to-noise estimate of 2.57, and the centroid fit gives 3.56. The initial Gaussian-width screen gave 5.76 at the Horizons prediction using a different local noise statistic. These estimates reflect two distinct photometry procedures.

The same-band DR10 static reference gives S/N 0.89 at the fitted position. Matched comparison sources imply that a stationary object of the measured brightness would have S/N about 4.3 in this reference. The absence of a strong counterpart supports motion, subject to the limited depth and the possibility of variability. The fitted centroid's internal coordinate uncertainty is about 0.13–0.14″, so the orbit fit assigns 0.20″ per coordinate before the additional shared term. [DECam calibration archive](https://docs.astropy.org/projects/astroquery/en/stable/noirlab/noirlab.html) · [Legacy Surveys DR10](https://www.legacysurvey.org/dr10/description/)

## Independent orbit fit

The numerical fit starts from an approximate circular orbit built from one catalog line of sight, with 40 au as the initial distance. It never uses published **target** elements or a Horizons target state. It propagates a massless body in the barycentric J2000 frame using the Sun, planets, Earth's Moon, and Pluto from the JPL DE440s planetary kernel and matching gravitational parameters. Light travel time is iterated for the target position. Each ground observer uses its MPC parallax constants and the terrestrial-to-celestial transformation supplied by Astropy. The Newtonian model omits small-body perturbers and relativistic corrections. Residuals are evaluated in RA × cos(Dec) and Dec. Per-coordinate catalog uncertainties are used when available with a 0.04″ floor. The fallback is 0.15″ and a 0.05″ shared per-coordinate term is applied to observations from the same station and UTC night.

| Quantity | 21 catalog observations | Catalog plus September |
| --- | ---: | ---: |
| Observation arc, days | 716.03 | 1,048.19 |
| RMS, arcseconds per coordinate | 0.0532 | 0.0582 |
| χ² for stated weights | 7.950 (36 dof) | 8.915 (38 dof) |
| September radial residual, arcseconds | 0.403 | 0.120 |
| Semimajor axis, au | 43.57055 ± 0.01970 | 43.55606 ± 0.00990 |
| Eccentricity | 0.269414 ± 0.000918 | 0.268740 ± 0.000470 |
| Perihelion, au | 31.83206 ± 0.02616 | 31.85082 ± 0.01432 |
| Aug. 2030 sky major-axis formal 1σ, arcseconds | 3.917 | 2.145 |

The osculating elements are heliocentric at JD 2460654.0 TDB in the J2000 ecliptic frame. The August 2030 result is a geocentric prediction at 08:00 TDB on the 13th. Element and forecast uncertainties are local, linearized covariance estimates under the stated measurement model. The low χ² per degree of freedom is consistent with conservative weights. The quoted absolute uncertainties retain the assumed error scale. The September residual is 0.99 in Mahalanobis radius when the predicted position covariance and independent measurement covariance are combined.

Four independently imaged June and July 2023 candidates stay out of both fits. Their radial residual RMS changes from 0.223″ to 0.154″. A tighter integrator with a 55 au initial distance reproduces both solutions. A 30 au start with 0.25″ fallback and 0.08″ nightly shared errors gives reductions of about 62% for semimajor-axis uncertainty and 56% for the 2030 sky major axis. Doubling the September uncertainty to 0.40″ per coordinate gives smaller reductions of 27% and 25% respectively. The benefit depends on the adopted measurement uncertainty.

The date, pixel flags, plate reduction, and orbit consistency are reproducible. The September source is below 4σ in the empirical-PSF measurement and appears in a single usable exposure from that earlier season. The fitted orbit supports the association but cannot prove it. This is a candidate for independent remeasurement and submission review. [MPC observations API](https://docs.minorplanetcenter.net/tutorials/notebooks/mpc_tutorial_api_observations/) · [MPC station data](https://docs.minorplanetcenter.net/tutorials/notebooks/mpc_tutorial_api_obscodes/) · [JPL planetary kernel](https://naif.jpl.nasa.gov/pub/naif/generic_kernels/spk/planets/) · [MPC astrometry guide](https://docs.minorplanetcenter.net/mpc-ops-docs/astrometry/reporting-observations/)

![Orbit covariance comparison](../2023-PZ4-orbit-comparison.png)

## Check at fixed catalog-only positions

We tested forced photometry at the predicted positions in all seven usable frames. The identical Gaussian amplitude fit was applied to 80 trajectories offset by a fixed sky displacement of up to 10″. We standardized amplitudes separately on each detector using the median and median absolute deviation of those controls. The two July 28 images were averaged before combining nights. Both the predictions and the image positions in this check were fixed by the orbit fitted solely to the MPC catalog. The candidate positions were never re-centered.

Across all five later nights, the mean score at the predicted position was 4.33, above the strongest shifted control at 1.72. The later path still ranks first when any one of the five nights is removed. In September alone it was 2.61, above the strongest shifted control at 2.04. This strengthens the case that the later frames track 2023 PZ4. The September frame still contains a faint single-epoch signal. The 80 local controls give a descriptive rank for the data already inspected. Neighboring positions can be correlated, and the comparison does not estimate a survey-wide false-alarm probability.

## Reproduction

Run from the project directory. The earlier screen can be replayed as described in the project README. The orbit input manifest pins the ephemeris, gravity kernel, wide reference and quality mask. The accompanying SHA-256 manifest pins the catalog, station records, scripts and results. On this Windows run, Python was 3.13.17, NumPy 2.5.5, SciPy 1.18.1, Astropy 8.0.3, astropy-iers-data 0.2026.11.30.0.36.9, PyERFA 2.0.1.5, jplephem 2.24, Requests 2.34.2 and Matplotlib 3.11.2.

```powershell
$env:OPENBLAS_NUM_THREADS = '1'
python fetch_pz4_replay_inputs.py .
python fetch_pz4_replay_inputs.py orbit-inputs
python fit_pz4_orbit.py orbit-inputs mpc-2023-PZ4.json orbit-baseline-replay.json
python remeasure_pz4_precovery.py pz4-c4d_220915_043646_ooi_i_v1-neighbor.fits orbit-inputs/september-dr10-wide.fits orbit-inputs/september-dq.fits orbit-baseline-replay.json september-astrometry-replay.json
python assemble_pz4_orbit_input.py september-astrometry-replay.json pz4-source-fits.json archive-orbit-input-replay.json
python fit_pz4_orbit.py orbit-inputs mpc-2023-PZ4.json orbit-comparison-replay.json --archive archive-orbit-input-replay.json
python fit_pz4_orbit.py orbit-inputs mpc-2023-PZ4.json orbit-fine-replay.json --archive archive-orbit-input-replay.json --fine --seed-distance 55
python fit_pz4_orbit.py orbit-inputs mpc-2023-PZ4.json orbit-weight-replay.json --archive archive-orbit-input-replay.json --fallback 0.25 --nightly 0.08 --seed-distance 30
python fit_pz4_orbit.py orbit-inputs mpc-2023-PZ4.json orbit-conservative-replay.json --archive archive-orbit-input-replay.json --september-error 0.4
python verify_pz4_orbit.py mpc-2023-PZ4.json september-astrometry-replay.json orbit-comparison-replay.json orbit-fine-replay.json orbit-weight-replay.json orbit-conservative-replay.json
python plot_pz4_orbit_comparison.py orbit-comparison-replay.json 2023-PZ4-orbit-comparison.png
python score_pz4_fixed_track.py mpc-2023-PZ4.json orbit-baseline-final.json orbit-inputs pz4-image-screen.json . fixed-track-replay.json
python verify_pz4_fixed_track.py fixed-track-replay.json
```

The checker prints `September offset 0.403 -> 0.120 arcsec. Delta chi-square 0.965` and `332.16-day potential arc extension`.

OpenAI Codex developed the reduction and orbit fit, reviewed the scientific literature, checked the results, and drafted the note.

A [2019 follow-up](../archive-2019/README.md) adds three candidate DECam measurements. An orbit fit that used those three candidates and the MPC catalog predicted the withheld September 2022 position to 0.172″.
