# Can another telescope settle the Wolf 1455 interpretation?

**15 December 2026 · Reproducible computation · Stellar census inconclusive**

The strongest independent result is a recurring **roughly 2.95-day brightness modulation**, distinct from the 2.81-day spectroscopic signal. The strongest evidence about the discrepant velocity comes from remeasuring the same Gaia visit. We found no usable external velocity series in the successful searches documented below.

## Ground and space photometry

| Telescope and product | Time series used | Highest peak in 0.1–4 cycles/day |
|---|---:|---:|
| NGTS in Chile, unflagged | 94,329 measurements in 1,141 half-hour bins | 2.95604 d |
| TESS sector 6, corrected flux | 14,608 cadences | 1.47935 d |
| TESS sector 32, corrected flux | 17,604 cadences | 2.95283 d |
| TESS sector 98, QLP aperture flux | 12,248 cadences | 2.94747 d |

The peak positions are grid values. They carry no implied precision beyond the sampling and signal stability. Sector 6 is consistent with a first harmonic. The different grid in [the initial analysis](run.txt) shifts the TESS estimates slightly. The sector 98 systematics-corrected series also peaks at 2.94747 days, while strong detrending largely removes the signal. The aperture blends the pair. Rotation or activity could account for this modulation. A distinct brightness period is not evidence of another companion.

The [NGTS](https://www.eso.org/qi/catalog/show/342) light curve has 194,551 records. We take flag zero, average in fixed HJD half-hour bins and give the bins equal weights. A second pass removes deviations exceeding 2,000 flux units from the catalog mean. Both passes find the same peak. In the clipped series the Lomb–Scargle power is 0.476 at the peak and 0.023 at 2.8078 days. Splitting at HJD 2457390 gives peaks at 2.949 and 2.956 days. Folding at 2.8078 days into 32 bins gives at least 22 half-hour means per bin. The deepest median deficit is 0.37%. This simple test can miss narrow, diluted or grazing eclipses. It is not a completeness bound.

### Where does the variability come from?

Two Zwicky Transient Facility g-band series near B follow TESS sector 32. Their nightly magnitude correlations with TESS are 0.881 (11 nights) and 0.935 (6 nights). Omitting one night at a time gives 0.806–0.904 and 0.920–0.970. These are overlapping fields with some common nights. Sector 6 has just five usable nights in one field, and its result is unstable. We use zero ZTF flags and the median TESS magnitude within ±0.025 days of each ZTF time, requiring at least five samples. Average by integer heliocentric JD. We neglect the small clock and heliocentric versus barycentric differences for this broad window. These observations cannot set a precise orbital phase.

At each sector's dominant frequency, [photometry.py](photometry.py) fits sine and cosine terms to the TESS flux and its two spatial first moments, with pointing offsets through second order, time through second order, a constant and median background. It projects the moment coefficients onto the integrated flux modulation and subtracts the median image centroid. In 5×5 and 7×7 pixel apertures the variable signal lies toward B by 0.25–0.30 pixel in sector 6 and 0.095–0.108 pixel in sector 32. The A–B separation in these projected coordinates is only 0.31–0.33 pixel. Off-axis displacement, pointing errors, aperture effects and unresolved neighbors preclude secure localization. The ZTF matches and the displacement favor variability on B's side of the blend.

The two high-quality 2MASS entries are 6.156 arcseconds apart in November 2000. Both carry `ddd` contamination flags. They support a wide pair identification. They cannot resolve the suggested inner orbits or provide reliable component masses.

## Which velocity fits the disputed spectrum?

At BJD(TCB) 2457499.59346 the published B velocity has the largest reported error in the series, 15.78 ± 4.00 km/s. Its offset from the arithmetic mean of the 24 published values is **+6.20 km/s**. We can compare relative shifts without assigning an absolute velocity to any reference spectrum.

[velocity_audit.py](velocity_audit.py) uses B's spectra alone to estimate relative shifts. Subtract a five-bin Gaussian smooth and resample each spectrum by cubic interpolation over trial shifts from −80 to +80 km/s. Normalize each window to unit length. Start all shifts at zero. At each of eight iterations compare each spectrum with a mean of the other training groups' aligned spectra, maximizing normalized correlation with a parabolic correction at the peak. Subtract the training mean. For prediction, repeat the entire template construction inside each of the 19 group holdouts. A test spectrum contributes to its own measured shift but never to the training template. The fast period search window and sky template remain conditional as in [the original methods](METHODS.md).

| Spectral window | Disputed visit relative to the mean | Fast-only held-out RMS | With slow orbit |
|---|---:|---:|---:|
| 846.6–858 nm outside Ca II | +31.91 | 4.95 | 2.66 |
| 858–869.5 nm outside Ca II | +38.54 | 3.74 | 3.77 |
| Within 0.35 nm of Ca II centers | +36.76 | 4.90 | 2.25 |
| Full 846.6–869.5 nm | +38.50 | 4.76 | 1.77 |

All values in km/s. The first two regions exclude ±0.6 nm around the calcium lines. All four recover the fast signal. The red region gives no prediction gain for the slow orbit. The full window overlaps the others.

A second check scores the **flux samples**. For each fold align training spectra according to each velocity prescription, form the mean template and shift it back to the test wavelengths. Compare the sum of squared residuals in high-pass flux units. The archive uses even its test-visit velocity, whereas both orbit models predict test velocities from training calcium cores. Across the full wavelength window the archive, constant, fast and two-orbit scores are 37.305, 41.902, 36.190 and 35.385. At the disputed visit the archive scores 2.655 and the two-orbit fit 1.966. The two-orbit prediction improves on the archive for 18/24 visits and still wins in aggregate without the two least precise visits. Errors between pixels are correlated. These differences are diagnostic, with no calibrated likelihood interpretation.

**Interpretation.** A large relative redshift fits several parts of this spectrum better than the published shift. The pipeline cause, absolute velocity and contribution of line-profile variability remain unresolved. The last NGTS timestamp is roughly two hours before that visit and measures brightness only. Confirmation requires independent high-resolution spectra resolving A and B, ideally over many short cycles at widely separated slow phases, plus constraints on masses and light ratios.

## Coverage and reproducibility

The [recorded searches](archives.txt) include Keck HIRES, KPF, NIRSPEC, NIRES, ESI, NIRC2 and OSIRIS within 43.2 arcseconds of the pair midpoint, ESO raw pointings within 72 arcseconds, SDSS DR19 spectroscopic and APOGEE tables in a small surrounding box, and the specified GAVO LAMOST and RAVE tables within 21.6 arcseconds. ESO, CADC and IRSA footprint queries included spectra, cubes and time series. The CADC matches were TESS and IRSA returned a SPHEREx sky cube. Neither supplies resolved precision velocities for the pair. Pointing queries can miss off-axis targets. Access failures for Gemini, VizieR and NOIRLab do not count as null results. No claim is made that all archives were searched.

Run `python replay.py` as in the [main report](README.md). The offline run checks [archived query responses](data/searches.zip), [photometry](photometry.txt) and [velocity re-extraction](velocity_audit.txt). The optional `python archives.py --fetch` repeats the recorded cone and box searches at their current endpoints. See [input provenance](SOURCES.md) for the individual light curves and pixel file hashes.
