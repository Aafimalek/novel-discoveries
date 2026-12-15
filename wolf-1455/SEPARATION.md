# Can the public data identify five stars?

**Reproducible computation · 15 December 2026.** A luminous companion to A is favored. B's fast secondary has a repeatable spectral signature. Neither a separate moving spectrum of B's outer companion nor the binding of the wide system is secure. See the [paper](paper/wolf-1455.pdf), [data provenance](SOURCES.md#spectral-separation-and-resolved-colors) and [offline checks](README.md#reproduce-the-analysis).

## What changed for A

The earlier mass test assigned one measured shift to one star. If two moving sets of lines overlap, that shift can track a changing blend. The earlier 4–14% estimates of companion light were conditional predictions from that one-tracer model. We now fit the spectra directly.

The [Fourier separation](disentangle.py) uses all 18 visits of A and 24 of B. We subtract a six-pixel Gaussian smooth, interpolate to uniform log wavelength, taper the ends with a Tukey window of parameter 0.13 and mask the calcium triplet with ramps from 0.55 to 0.85 nm. We retain positive modes 1–280. For each proposed orbit a Doppler shift becomes a phase rotation in Fourier space. At every frequency we solve for complex line patterns with a ridge penalty of 0.5. The shared model fits one pattern for both components of A and permits unequal line strengths. The B template test uses this A pattern with separate nonnegative strengths. The continuum has been removed, so a strength is not a photometric light fraction. The optimizations are local and the templates approximate spectra that can vary with activity.

| A model | Held-out squared error | Improvement from switching to the shared pair |
|---|---:|---:|
| Single shift | 4.23482 | 5.17% |
| Shift plus stationary copy | 4.15819 | 3.42% |
| Width proportional to absolute orbital velocity | 4.06186 | 1.13% |
| Oppositely moving copies | 4.01581 | — |
| Two free spectra | 4.27799 | — |

The shared pair wins 12 of 16 time groups against each of the first three controls. Its amplitudes of 15.49 and 17.25 km/s persist across the blue and red windows and all group omissions. Two independent spectra also favor comparable amplitudes in sample, but their prediction error exceeds that of one spectrum. The extra freedom fits noise. The shared-template result is sensitive to the assumption of similar spectra.

## Which components of B survive the controls?

The slow velocity shapes come from astrometry, with the sign chosen for each source. A fast sinusoid comes from the B calcium shifts. The main comparisons condition on those shapes and omit one group of visits at a time. Groups break at gaps exceeding one day. We compare summed squared errors over the held-out Fourier coefficients. These are diagnostic losses without a calibrated pixel covariance. A gain does not establish a census.

* **Fast secondary.** In B the shared-template fit gives fast amplitudes 30.93 and 59.15 km/s in opposite directions. The second amplitude is 59.75 and 58.82 km/s in the blue and red halves. The slow subsystem and outer amplitudes are 4.95 and 10.33 km/s. The outer value ranges from 3.97 to 17.18 on omitting groups.
* **Competing models.** With the fast phase estimated again in every training fold, the three moving spectra beat one in 16/19 groups. They beat an inner pair plus a stationary spectrum in only 6/19. Holding the inner tracks fixed, a reference at A's rest velocity and an approximation to light spilling from A both give slightly smaller aggregate errors than the moving outer spectrum. The latter uses A's two predicted shifts at B's visit times, with a single refitted amplitude for the blend. This is a contamination control, not an instrument simulation. [Code](controls.py) · [results](controls.txt)
* **Scrambling.** For each omitted component we fix the other tracks from the reduced model, cross-correlate residuals against the A pattern and maximize over trial semiamplitudes. The inner grid spans 20–160 in steps of 2 km/s. The outer grid spans 0–40 in steps of 1. Reassign whole phase vectors among visit groups of equal size. Of 999 random reassignments, 0 match or exceed the inner peak and 36 match or exceed the outer peak. This is conditional on selected models, shared data and a fitted frequency. It is not a discovery probability.
* **Recovery.** For each trial we randomly reverse the sign of whole residual groups. We add a copy of the exact template at 60 or 14 km/s and require the peak to fall within 5 km/s and exceed the 95th percentile of the no-injection maxima. At line strength 0.10 relative to the A reference this recovers 410/500 inner and 394/500 outer trials. These are optimistic matched-template checks. The same simulation supplies the noise threshold. The random seed is 1455. [Full output](disentangle.txt)

## Independent information from the colors

The [field test](field.txt) uses 64 nearby DR3 comparison sources. For each target we shift controls within 0.10 mag in BP−RP to its color using the median pairwise slope of all 64. Relative to those medians, A and B are brighter in G by 0.61 and 0.69 mag. The low-RUWE selection favors well-behaved astrometry. Neither the magnitude offsets nor counts of brighter controls are binary probabilities.

The [six-band fits](colors.py) add fluxes from an empirical dwarf sequence, interpolating magnitudes in mass. We use DR4 distances, equal weights in BP, G, RP, J, H and Ks and zero extinction. In a grid from 0.08 to 0.80 solar masses with step 0.005, A's residual falls from 0.166 to 0.013 mag for two stars. B's falls from 0.184 to 0.058 to 0.020 mag for one, two and three stars. Optical data alone give B residuals of 0.022 and 0.020 mag for two and three. Both 2MASS sources have diffraction-spike flags, and the sequence uses older Gaia passbands. We do not fit age, metallicity, reddening or spots. A composite has more parameters and can absorb calibration errors.

In a second grid we require the photocenter semimajor axis to agree within 3% and assume the same side of the barycenter as the primary. This tolerance is a sensitivity choice. Primary masses run from 0.35 to below 0.72 and companions from 0.08 to below 0.72 by 0.002 solar masses. B's inner secondary uses the spectroscopic mass ratio. The resulting example has A masses 0.584 and 0.530, B masses 0.532, 0.278 and 0.362. In contrast the fitted spectral amplitudes at the sky inclination imply totals 0.879 and 0.436 solar masses. This tension is particularly severe for B. The grid illustrates possibilities and does not supply five measured masses.

## Binding

At 253.6 au projected separation, the catalog transverse speed is 2.406 km/s. The non-calcium template offset is 2.281 km/s. With calcium included it is 0.409 km/s. Neither catalog flags a systemic velocity. At the first offset, binding requires at least 1.57 solar masses and the illustrative 2.286 solar mass system would need depth below about 268 au. The formal depth uncertainty from catalog errors in quadrature is about 17,200 au. [Sensitivity to mass and velocity](colors.txt). Thus matching sky motion and plausible binding energy do not determine a three-dimensional orbit.

The decisive missing observations are independent, spatially separated velocities of A and B across the long cycles, detection of the third pattern in B with the predicted slow motion, and better constraints on relative depth or wide-orbit curvature.

## Machine-readable products

Run `python replay.py` with the pinned requirements. The run recalculates the six CSV products in a temporary directory. For standalone regeneration run `python disentangle.py <existing-output-directory>`. Outputs without a directory go to the current directory.

* [A](A-separated.csv) and [B](B-separated.csv) contain the filtered contributions from the independent-template fits, with the zero mode removed. These reconstructions are conditional, not individually resolved stars.
* [A](A-model.csv) and [B](B-model.csv) give shared-template predicted shifts at the visit epochs in km/s relative to A's template origin. The day column is the velocity time minus 2739.375. These are model predictions.
* [A](A-folds.csv) and [B](B-folds.csv) give prediction losses and fitted parameters for each omitted group. In B, p is the primary, i the fast secondary, o the moving outer pattern and s a stationary copy. K columns use km/s. The trailing strength columns are dimensionless. In the text logs unused optimizer coordinates for absent tracks remain at their initial values and have no physical interpretation.
* [colors.py](colors.py), [field.py](field.py) and [controls.py](controls.py) run independently offline. See [source data](SOURCES.md) for query and calibration details.
