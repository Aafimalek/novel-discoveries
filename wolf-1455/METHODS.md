# What the checks measure

All fits are deterministic. There is no random seed. Computation used CPython 3.13.17 on Windows, NumPy 2.5.5, SciPy 1.18.1 and Astropy 8.0.3 with one OpenBLAS thread. The replay starts each calculation in a fresh interpreter and checks the per-visit output to 0.005 in the recorded units to allow for numerical variation.

## Motion on the sky

Run `python check.py` for the [baseline results](run.txt). Times are in days relative to J2017.5. The orbital phase uses the barycentric time. Each transit contributes the median along-scan centroid of at least three usable CCDs, excluding the first (sky mapper) slot. A usable slot has a finite position and scan angle and positive quoted error. The transit medians have equal weight. The fit uses mean scan directions, a transit parallax factor and a linear proper motion. This simplified treatment does not replicate Gaia's calibrations or use a full CCD covariance model.

For period P, eccentricity e and periastron time T, solve Kepler's equation for eccentric anomaly E. Project the two coordinates cos(E) − e and √(1 − e²) sin(E) onto each scan direction. Fit the four projection coefficients and five standard astrometric terms by least squares. Search 1,800 circular trial periods spaced logarithmically over 60–1,800 days, then optimize P, e and T from eight starting phases at the best circular period. The catalog orbital periods do not enter the search.

The singular values of the fitted 2 × 2 projection matrix are the angular semimajor axis and that axis times |cos i|. The unobserved coordinate is proportional to its second right singular vector, with magnitude given by the square root of the difference of squared singular values. Differentiate that coordinate and convert via parallax to get a velocity template. Its overall sign is ambiguous. The CSV chooses a positive first coordinate coefficient and the velocity fit allows either sign.

The first velocity diagnostic uses the published uncertainties, no extra jitter and either zero or unit template amplitude with both possible signs. For B, refit an intercept and a sinusoid at the peak of the weighted 0.5–1,500 day Lomb–Scargle search. The complete sample gives weighted squared residual sums of 77.32 without and 86.60 with the unit template. The best unconstrained absolute scale is 0.312. For A, the corresponding sums are 387.60 and 190.12. These are in-sample diagnostics. The additional short-period astrometric test leaves out integer days, refitting only the linear terms with the long elements fixed.

## Extracting spectral shifts

Run `python spectra.py trial.csv` for the [spectral analysis](spectra.txt). The archive's normalized spectra are already on a barycentric wavelength grid. Match every spectrum by transit ID. Fill missing bins with continuum level one before smoothing. Estimate each relative shift on a grid from −65 through +80.75 km/s at 0.25 km/s spacing. Grid spacing is not a measurement uncertainty.

* **Other lines.** Take the median spectrum of A as a reference. Subtract a Gaussian smooth of width six bins from each spectrum, shift the reference by cubic interpolation, and maximize the dot product with the unit-normalized shifted reference. Use 846.5–869.5 nm, excluding ±0.40 nm around each calcium line. The reference is assigned 14 km/s as a conventional origin. A fitted intercept absorbs it.
* **Calcium cores.** The three broad troughs have bright centers in B. Following their minima can give an apparent reversal. Instead subtract a Gaussian smooth of width 2.5 bins and maximize the summed response to positive Gaussian kernels of dispersion 11 km/s at the Doppler-shifted triplet wavelengths. A changing core shape can bias this proxy. There is no identification here of a second set of moving lines.

The B velocity values and fitted orbital parameters are absent from the extraction. Both approaches were chosen after inspecting the spectra and comparing alternatives. They share one underlying observation at each time. The absorption-line result is particularly sensitive to template mismatch. Neither velocity scale can establish a precise systemic speed.

## Predictions and controls

Join consecutive visits no more than one day apart into groups. For B, leave each of 19 groups out in turn. Fit an intercept and sinusoid on the other groups with equal visit weights, with or without one signed coefficient on the astrometric template. Optimize the fast period separately in each training fit within ±0.002 days of the full published-velocity scan peak. The harmonic variant adds a sine and cosine at double the frequency. Pool squared errors over held-out visits, then take the square root of their mean. A win means a smaller RMS for that group. The CSV contains observed velocity proxies and signed observed-minus-predicted errors for both fits. Group numbering starts at zero.

The slow template uses all sky transits, including those contemporaneous with held-out velocities. The fast peak was identified on the whole sample. The comparison tests conditional prediction of velocities, with possible shared instrumental errors. It is not a blind search for either period. The phase diagnostic shifts mean anomaly in two-degree steps at fixed eccentricity and period, re-optimizing the fast fit and signed scale on all visits. Of 179 alternatives, zero fit better for the other lines, six for the cores and 122 for published velocities. Adjacent shifts are correlated. These counts are not false-alarm probabilities.

Run `python stress.py` for the [controls](stress.txt).

* For sky prediction split time-ordered groups into five contiguous blocks. Repeat the entire period search on each training set. Compare against a cubic path plus parallax, and against linear motion, parallax and free annual and semiannual sine and cosine terms in each coordinate.
* For A compare a constant velocity to a scaled sky template plus intercept over 16 group holdouts. Rebuild the reference from training spectra for each fold. The all-lines, non-calcium and calcium-window fits all use absorption cross-correlation here.
* For B repeat with pre-filter separation of the pixels, using only bins within 0.35 nm of a calcium center for the cores and beyond 0.50 nm for the other lines. Normalize the smoothing kernels over retained B pixels. Separately vary the mask, smoothing and core width in the spectral analysis. Test the two noisiest visits by an archive-error cut at 3 km/s. The threshold and extraction choices were exploratory.
* Substitute A's orbit, a linear drift, and individual annual sine and cosine terms for B's template. These one-coefficient controls do not rule out more complex instrument or activity effects.

## Conditional masses

The projected binding requirement uses transverse speed squared times projected separation divided by twice the gravitational constant. Unknown depth and relative radial motion can raise the requirement. The simple spectral extractions cannot provide the absolute systemic velocities needed here.

For illustration solve m³/(M + m)² = f in solar units. For a dark companion with negligible light, use the photocenter semimajor axis cubed in au divided by period squared in years. For a circular edge-on spectroscopic orbit use P K³/(2πG). The selected primary or subsystem masses are scenarios, not measurements.

| Input | M = 0.4 solar masses | M = 0.6 solar masses |
|---|---:|---:|
| A, dark companion | 0.050 | 0.065 |
| B, outer dark companion | 0.094 | 0.121 |
| B, inner minimum from other lines | 0.123 | 0.158 |
| B, inner minimum from calcium cores | 0.138 | 0.176 |

The two B inner estimates describe the same hypothetical companion. Light dilution changes the relation between the photocenter and the primary. Activity and blending can change K. These calculations neither measure five stellar masses nor establish a dynamically stable hierarchy.
