"""Run from the paper folder with reportlab==5.1.3."""

import csv
from pathlib import Path
from layout import Note

n = Note(
    "wolf-1455.pdf",
    "Stellar multiplicity   /   Wolf 1455",
    "Testing a five-star interpretation of Wolf 1455",
    "#006960",
)
n.page("01    Observations")
n.title(
    "Testing a five-star interpretation of Wolf 1455<br/>with epoch spectra and independent photometry"
)
n.sub("Abstract")
n.para(
    "Wolf 1455 is a visual double with three orbital periods in Gaia Data Release 4. We tested whether the star tracing the 2.81-day spectroscopic signal in component B shares its 548-day astrometric motion. Adding the sky-derived velocity curve reduced out-of-group prediction error from 4.76 to 1.77 km/s when templates were learned from B's spectra alone. The published velocities gave the opposite result. Independent ground and space photometry recovered a separate modulation near 2.95 days. A binary plus a hierarchical triple is plausible. The measurements do not secure five stellar masses or gravitational binding of the wide pair."
)
n.sub("1   The question posed by a visual double")
n.para(
    "LDS 845, also known as Wolf 1455, consists of two visible sources in Orion. A 2000 observation by 2MASS separates the two high-quality detections by 6.16 arcseconds. The two sources are 6.31 arcseconds apart in Gaia. We use A for Gaia source 3016443153610826240 and B for 3016443153609702912. Both have proper motions above 200 milliarcseconds per year. The fitted parallaxes of 24.89 and 24.84 mas imply a mean distance of 40.2 pc."
)
n.para(
    "The projected separation is 254 au. The transverse velocity difference of 2.40 km/s requires at least 0.82 solar masses for binding, from the escape-speed condition at projected separation. Unmeasured depth and relative radial speed can increase this requirement. The two points could each conceal a subsystem. The key question is whether both signals assigned to B follow a shared orbit."
)
n.table(
    [200, 77, 110, 115],
    [
        ["Observable", "Visits", "Reanalysis (d)", "Gaia DR4 (d)"],
        ["A   /   sky motion", "77", "387.12", "388.02"],
        ["B   /   sky motion", "73", "547.94", "547.43"],
        ["B   /   radial velocity", "24", "2.807663", "2.807611"],
    ],
)
n.caption(
    "Table 1. Comparison with the published alternative astrometric solutions and the single-lined spectroscopic solution [1, 2]. The reanalysis uses observations from the same mission."
)
n.sub("2   An exploratory selection")
n.para(
    "We screened positive-parallax multiple-orbit entries for pairs 1 to 150 arcseconds apart, consistent within four combined parallax errors, with projected velocity differences below 5 km/s and both reported significances above five. Two-body solutions informed target selection. This search cannot estimate the frequency of five-star systems. Gaia already reported all three periods. Our contribution is a test of their proposed connection."
)
n.page("02    Orbital tests")
n.sub("3   Predicting motion from the sky")
n.para(
    "For each transit we retained the median of at least three usable along-scan positions after excluding the sky mapper. For each trial Kepler orbit we fitted two coordinates, two proper motions, parallax and four orbital projection coefficients. A logarithmic scan over 1,800 circular periods from 60 to 1,800 days initialized eccentric fits at eight phases. The fitted eccentricities were 0.540 for A and 0.484 for B, with photocenter semimajor axes of 0.089 and 0.198 au."
)
n.para(
    "A's period is near a year and the primary Gaia solution carries flags. Repeating the search with each of five consecutive time blocks omitted gave training periods of 386.66 to 388.02 days for A and 546.34 to 548.67 days for B. Held-out positional errors were 0.093 and 0.246 mas RMS. An annual ellipse plus first harmonic gave 0.818 and 5.018 mas. These are simplified fits to transit medians, without a full calibration covariance."
)
n.para(
    "The two singular values of the sky projection matrix determine the missing coordinate up to sign. Differentiating it gives a radial-velocity template. For B the implied semi-amplitude is 3.04 km/s if the measured light center follows the luminous primary. A free signed amplitude allows the photocenter and spectral tracer to differ. It does not determine the light ratio."
)
n.sub("4   Velocity prediction for B")
n.para(
    "We grouped consecutive visits separated by at most a day. In each of 19 folds we withheld one group and refitted a constant plus a sinusoid, refining its period within 0.002 days of the previously identified peak. A competing model added the sky template with one fitted coefficient. We pooled the squared errors of the 24 withheld velocities with equal weights."
)
rows = list(csv.DictReader(Path("../velocities.csv").open()))


def rms(key, which):
    return (
        sum(float(r[key + "_" + which + "_error"]) ** 2 for r in rows) / len(rows)
    ) ** 0.5


n.label(55, n.y - 6, "PREDICTION ERROR   /   km per second", 9, n.muted, True)
n.label(557, n.y - 6, "Fast only     With orbit", 9, n.muted, True, "right")
for j, (key, label) in enumerate(
    [
        ("archive", "Published velocities"),
        ("other", "Non-calcium lines"),
        ("cores", "Bright calcium cores"),
    ]
):
    y = n.y - 30 - j * 32
    a, b = rms(key, "fast"), rms(key, "both")
    n.label(55, y - 3, label, 10.2)
    n.line(176, y, 436, y, "#dae3e7", 1)
    n.line(176 + 40 * a, y, 176 + 40 * b, y, n.muted, 1.5)
    for val, col in [(a, n.muted), (b, n.accent)]:
        n.c.setFillColorRGB(1, 1, 1)
        n.c.setStrokeColorRGB(0.2, 0.3, 0.4)
        n.c.circle(176 + 40 * val, y, 4, fill=1, stroke=1)
    n.line(176 + 40 * b - 4, y, 176 + 40 * b + 4, y, n.accent, 8)
    n.label(488, y - 3, f"{a:.2f}", 10, n.muted, True, "right")
    n.label(550, y - 3, f"{b:.2f}", 10, n.accent, True, "right")
n.y -= 115
n.caption(
    "Figure 1. Circles show the fast fit. Squares include the slow orbit. Each horizontal track runs from 0 to 6.5 km/s. All three series share the same observing times."
)
n.para(
    "Cross-correlation with the median spectrum of A outside the calcium triplet and a positive matched filter on B's bright calcium cores give correlated estimates. The gains persist after separating their pixels before filtering. In contrast, the archive series deteriorates. Dropping the two largest published errors changes its comparison to 3.19 versus 3.13 km/s. The primary test keeps both visits."
)
n.para(
    "For a phase check we shifted the sky template in steps of two degrees and refitted the amplitude. Of 179 alternatives, none improved the non-calcium fit and six improved the bright-core fit, compared with 122 for the published velocities. These comparisons use the full sample. Correlated offsets and exploratory feature choices prevent a false-alarm interpretation."
)
n.page("03    Velocity discrepancy")
n.sub("5   Testing a disputed shift without a template from A")
n.para(
    "The largest quoted error occurs at BJD(TCB) 2457499.59346. Gaia reports 15.78 ± 4.00 km/s, just 6.20 km/s above the series mean. A bright center between two absorption minima can mislead a trough-based estimator. We therefore estimated relative shifts from B alone, starting from zero shifts and using the normalized barycentric spectra [2]."
)
n.para(
    "For each wavelength interval, subtract a five-bin Gaussian smooth, interpolate by cubic splines and normalize to unit length. Repeatedly align spectra to a mean template excluding their own observing group, refining each correlation maximum with a parabola. After eight iterations, report the shift relative to the series mean. For prediction, rebuild the templates from training groups alone. The velocity grid spans -80 to +80 km/s in steps of 1 km/s."
)
n.table(
    [205, 97, 93, 107],
    [
        ["Window", "Visit offset", "Fast RMS", "Both RMS"],
        ["846.6 to 858 nm, outside Ca II", "+31.91", "4.95", "2.66"],
        ["858 to 869.5 nm, outside Ca II", "+38.54", "3.74", "3.77"],
        ["Calcium windows", "+36.76", "4.90", "2.25"],
        ["Full spectrum", "+38.50", "4.76", "1.77"],
    ],
)
n.caption(
    "Table 2. Relative velocities and prediction errors in km/s. The two outer masks exclude ±0.6 nm around 850.035, 854.444 and 866.452 nm [3]. Calcium windows extend ±0.35 nm. The full interval overlaps the others."
)
n.para(
    "All four estimates favor a much larger relative redshift at this visit. The slow orbit improves full-spectrum prediction, but the long-wavelength non-calcium region shows no gain. Different windows sample the same visits. These comparisons cannot isolate a particular pipeline failure, exclude activity or supply an absolute radial velocity."
)
n.sub("6   A test in the measured flux bins")
n.para(
    "For each fold, align training spectra with a candidate velocity prescription, average them and shift that template back to test wavelengths. The published prescription uses even the held-out visit's catalog velocity. Both fitted prescriptions predict that visit from the remaining calcium-core shifts. The sums of squared high-pass flux residuals are 41.902 for constant velocity, 37.305 for the archive, 36.190 for the fast fit and 35.385 for both orbits."
)
n.para(
    "At the disputed visit the combined model scores 1.966 versus 2.655 for the archive. It improves 18 of 24 visits. The comparison favors the larger shift, but the residuals are correlated and the score is not a likelihood ratio. A's published velocities separately improve from 4.40 to 2.56 km/s RMS when its own sky orbit is added to a constant. For both stars the inferred amplitudes depend on spectral tracer."
)
n.para(
    "Every group prediction is conditional on prior identification of the short period and the full astrometric fit. At a given visit the instrument, pointing and wavelength calibration are shared across masks. Correlated errors therefore remain possible even when the windows do not overlap."
)
n.page("04    External evidence")
n.sub("7   A recurring brightness modulation")
n.para(
    "The Next Generation Transit Survey observed the blended pair on 136 nights. We averaged 94,329 unflagged measurements in 1,141 half-hour bins. A Lomb-Scargle scan from 0.1 to 4 cycles per day peaks at 2.956 days, with power 0.463 versus 0.020 at 2.8078 days. Removing 19 extreme fluxes leaves the peak unchanged. The last point is roughly two hours before the disputed Gaia visit. A brightness measurement cannot supply the missing velocity."
)
n.para(
    "TESS recovered 2.953 days in sector 32 and 2.947 days in sector 98 aperture photometry. Strong detrending in sector 98 largely removes the variation. The sector 6 peak of 1.479 days is close to half the longer period. Two ZTF g-band series near B track TESS sector 32 with nightly correlations of 0.881 and 0.935 across 11 and six nights. The fields share some nights. Spatial moments of the varying TESS light shift toward B in both early sectors. A separation of only about 0.3 pixel prevents a secure identification."
)
n.para(
    "The photometric cycle could trace stellar activity. It supplies no secure eclipses at the spectroscopic period. The selected ESO, Keck, SDSS, LAMOST, RAVE, CADC and IRSA searches yielded no independent resolved velocity series. Pointing, coverage and archive access limit this conclusion [4]."
)
n.table(
    [206, 92, 102, 102],
    [
        ["Light curve", "Peak (d)", "Peak power", "At 2.8078 d"],
        ["NGTS unflagged", "2.956", "0.463", "0.020"],
        ["TESS 32 corrected", "2.953", "0.822", "0.387"],
        ["TESS 98 aperture", "2.947", "0.702", "0.009"],
    ],
)
n.caption(
    "Table 3. Lomb-Scargle powers on the same frequency grid prescription. Spectral leakage can raise power at a nearby frequency in a short observing window."
)
n.sub("8   What would establish five stars?")
n.para(
    "For a dark companion, the cube of the photocenter semimajor axis in au divided by the squared period in years gives the companion mass cubed divided by the squared system mass in solar units. For assumed primary masses of 0.4 to 0.6 solar masses, A's inferred companion would be only 0.050 to 0.065 solar masses. The light ratio matters. Neither a stellar fifth component nor the binding of the wide pair follows from the three periods."
)
n.para(
    "Spatially separated spectroscopy should sample B's short cycle at several phases of the slow orbit. Measure whether its mean velocity follows the sky prediction and obtain calibrated systemic velocities for both stars. Resolved imaging and multiband light ratios would test the inferred masses."
)
n.sub("Data, attribution and references")
n.caption(
    "OpenAI Codex searched archives, performed the analysis, wrote code and drafted this note under Aafi Khan Malek's direction. Credit ESA/Gaia/DPAC, NGTS and ESO, NASA TESS via MAST, ZTF, 2MASS, IRSA and SIMBAD. Source queries, full acknowledgments and SHA-256 manifests accompany the code. Run python replay.py in wolf-1455."
)
n.link(
    "[1] Gaia Collaboration. The Gaia mission (2016). A&amp;A 595, A1.",
    "https://doi.org/10.1051/0004-6361/201629272",
)
n.link(
    "[2] Gaia DR4. Epoch radial velocity spectrometer spectra and radial velocities (2026).",
    "https://arxiv.org/abs/2612.04042",
)
n.link(
    "[3] Viswanathan et al. (2024). A&amp;A 683, L11. Calcium triplet wavelengths, Table 1.",
    "https://pure.rug.nl/ws/portalfiles/portal/963000987/aa47944-23.pdf",
)
n.link(
    "[4] Wolf 1455 analysis, data, archive search record and reproducibility instructions.",
    "https://github.com/Aafimalek/novel-discoveries/pull/49",
)
n.save()
