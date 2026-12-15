"""Run in the paper folder with reportlab==5.1.3."""

from pathlib import Path
import csv
from layout import Note

n = Note(
    "frb-20220912a.pdf",
    "Radio transients   /   FRB 20220912A",
    "Direction and rate of spectral changes in FRB 20220912A",
    "#146080",
)
n.page("01    Within-source comparison")
n.title("Direction and rate of spectral changes<br/>in bursts from FRB 20220912A")
n.sub("Abstract")
n.para(
    "Among 56 eligible multicomponent bursts of FRB 20220912A in CHIME/FRB Catalog 2, the 25 fastest absolute changes between the first and last fitted spectral peaks all point downward in frequency. The median absolute rate for 41 downward events was 3.19 MHz/ms, compared with 0.80 MHz/ms for 15 upward events. A separate ordering statistic measured on Stokes I data gave a downward sign for all 25 at three integration widths. The pattern is exploratory. It concerns fitted endpoints and cannot establish that the emission swept continuously between them."
)
n.sub("1   Which bursts rise in frequency?")
n.para(
    "Lower frequencies often arrive later in successive components of repeating fast radio bursts. Prior work on FRB 20220912A reports downward drift [1], and studies of burst pairs and CHIME morphologies give a broader context [2, 3]. Here we ask a narrower question. Among events from the same source, do rising and falling pairs share the same range of absolute endpoint rates?"
)
n.para(
    "We grouped all 4,539 events in CHIME/FRB Catalog 2, release 20251231 [4]. Of 340 multicomponent events, 56 pass the source and quality selection for this comparison. We sorted the components of each event by the catalog arrival time at 400 MHz and divided the last minus first fitted peak frequency by the positive elapsed time in milliseconds."
)
with Path("../results/events.csv").open() as f:
    rows = [
        r
        for r in csv.DictReader(f)
        if r["source"] == "FRB20220912A" and r["excluded"] == "False"
    ]
rates = sorted(
    [(float(r["last_mhz"]) - float(r["first_mhz"])) / float(r["gap_ms"]) for r in rows],
    key=abs,
    reverse=True,
)
assert (
    len(rates) == 56
    and sum(v > 0 for v in rates) == 15
    and max(rates[:25]) < 0
    and rates[25] > 0
)
n.y -= 9
n.label(55, n.y, "ABSOLUTE RATE RANK    /    FASTEST TO SLOWEST", 9, n.muted, True)
left = 102
for text, offset, col in [("Rises", 30, "#b95126"), ("Falls", 61, n.accent)]:
    n.label(55, n.y - offset - 3, text, 10, col, True)
    n.line(left - 3, n.y - offset, 554, n.y - offset)
for i, v in enumerate(rates):
    n.c.setFillColorRGB(*((0.72, 0.29, 0.13) if v > 0 else (0.075, 0.36, 0.49)))
    n.c.rect(left + i * 8.1, n.y - (30 if v > 0 else 61) - 7, 5.5, 14, stroke=0, fill=1)
n.line(left + 25 * 8.1 - 1, n.y - 10, left + 25 * 8.1 - 1, n.y - 74, n.ink, 1)
for i in [1, 10, 20, 25, 30, 40, 50, 56]:
    n.label(left + (i - 1) * 8.1 + 2, n.y - 87, str(i), 8, n.muted, False, "center")
n.y -= 102
n.caption(
    "Figure 1. Each mark is one burst. The vertical rule marks the end of the initial run of 25 falls across 21 dates. Its position was identified after inspection. The horizontal axis is rank, not physical speed."
)
n.para(
    "The fastest rise has magnitude 2.24821 MHz/ms. All rises occupy the slower 31 ranks. A mechanism that assigns direction independently of speed would have to account for this ordering. Fitted component selection, arrival-time shifts and the receiver band could also produce direction-dependent rates."
)
n.page("02    Robustness")
n.sub("2   How sensitive is the ordering?")
n.para(
    "We required the catalog repeater name FRB20220912A and rejected events where any component carried an exclusion or sidelobe flag. We imposed no minimum shift or spectral curvature in the main comparison. Each row below changes that selection independently. The last column counts falls faster than the fastest rise in that row."
)
n.table(
    [187, 55, 55, 70, 70, 65],
    [
        ["Selection", "Rises", "Falls", "Up rate", "Down rate", "Run"],
        ["Primary sample", "15", "41", "0.80", "3.19", "25"],
        ["Highest signal-to-noise per date", "13", "29", "0.53", "2.75", "17"],
        ["Exactly two components", "11", "25", "0.80", "3.03", "14"],
        ["Absolute change at least 20 MHz", "10", "34", "1.08", "4.37", "24"],
        ["Endpoint gap 5 to 60 ms", "11", "33", "0.95", "3.97", "21"],
        ["Both peaks inside the band", "14", "40", "0.66", "3.11", "24"],
        ["Include flagged events", "16", "50", "0.66", "3.20", "30"],
    ],
)
n.caption(
    "Table 1. Median absolute rates in MHz/ms. The band-interior criterion keeps both fitted peaks strictly between 400.21 and 799.99 MHz. Different selections overlap."
)
n.sub("3   Conditional rank comparison")
n.para(
    "To avoid treating the fastest observed rise as a fixed threshold, we ranked events by increasing absolute rate and summed the ranks of rising events. Dynamic programming counts subsets of 15 ranks with a sum no greater than observed. Dividing by the number of ways of choosing 15 of 56 ranks gives a one-sided fraction of 0.0001473. With only the strongest event per date the fraction is 0.0003772."
)
n.para(
    "These calculations assume exchangeability of direction labels at fixed counts. Bursts can be dependent within observing sessions, and the choice of source, statistic and sensitivity checks followed exploratory work. These fractions do not account for the entire search. They do not supply a discovery significance or an estimate of how commonly other sources behave this way."
)
n.sub("4   Dispersion and ordering")
n.para(
    "Changing the dispersion correction can reorder components at different frequencies. Holding fitted peaks fixed, we computed the change in dispersion measure that would bring the two endpoints to the same arrival time. For FRB20221206A this change is only 1.222 times the quoted error. Keeping only events beyond three quoted errors leaves 24 consecutive falls. Requiring ten leaves 20. Refitting the dynamic spectra could change the components themselves."
)
n.para(
    "The median asymmetry also persists separately in 2022 and 2023. The two subsets have 39 and 17 events respectively, with runs of 18 and seven falls. Neither year was a reserved validation sample."
)
n.page("03    Telescope data")
n.sub("5   A check on measured intensity")
n.para(
    "We read CHIME Stokes I dynamic spectra for all 56 source events and 56 comparison events. We retained good channels valid throughout the time series. At each endpoint we summed samples within 1.5 fitted widths of the arrival, with half-width at least 1 ms before imposing a cap of 49% of the endpoint gap. Two sensitivity runs used one and two widths. No modeled intensities or fitted peak frequencies enter the channel comparison."
)
n.para(
    "For each channel pair ordered from low to high frequency, multiply the early low-channel sum by the late high-channel sum and subtract the product in the opposite order. Sum over all pairs. Positive contrast indicates a shift toward higher frequencies. The sign is invariant under positive rescaling of either pulse. It need not match a change of the spectral peak in noisy or multipeaked data."
)
n.table(
    [212, 68, 74, 74, 74],
    [
        ["Catalog group", "Events", "1 width", "1.5 widths", "2 widths"],
        ["Target, rising", "15", "12", "12", "13"],
        ["Target, falling", "41", "39", "38", "39"],
        ["Other repeaters, falling", "56", "55", "55", "55"],
        ["Fastest 25 target events", "25", "25", "25", "25"],
    ],
)
n.caption(
    "Table 2. Counts agreeing in sign. The last row is contained in the second. The 1.5-width measurement agrees in 105 of 112 cases. The seven discrepancies remain in the archived data."
)
n.para(
    "The gate centers and widths, dispersion correction and masks come from the same observations and processing as the published fits. Agreement therefore tests a different observable conditional on those choices. Clipping, scattering, overlap and out-of-band peaks remain possible sources of bias. An independent Nançay sample [5] contains 197 negative and one positive corrected drift measurement among 696 rows, with 498 blank entries. The observing band and estimator differ. This supports a directional imbalance but cannot test the CHIME rate ranking."
)
n.sub("6   Why the comparison with other sources is weaker")
n.para(
    "In an exploratory subset with both endpoint spectral running parameters at most -100, all nine rises among 90 events from 28 repeaters belong to FRB 20220912A. The target contributes 34 events. Only three of 56 comparison events occur on or after 12 September 2022. Allowing any one source to collect the rises gives a pooled conditional fraction of 0.0000743. Preserving the rise counts on either side of that date changes it to 0.422."
)
n.para(
    "The observing era can therefore explain much of the apparent concentration across repeaters. A unique source effect cannot be inferred. This control motivates keeping the within-source ordering separate from the comparison across sources."
)
n.page("04    Interpretation and data")
n.sub("7   Interpretation and a prospective test")
n.para(
    "The 56-event result concerns how direction and magnitude are associated within one source. It is compatible with fast downward tracks and a separate class of more widely spaced pulses whose relative frequencies are less ordered. An alternative is that the fitting procedure or telescope response selects close pairs differently by direction. A large gap can join physically distinct pulses, so dividing two endpoint differences cannot establish an instantaneous drift rate."
)
n.para(
    "A prospective test could fix the same source, quality flags and endpoint definition before looking at new CHIME observations. Compare the median absolute rates for rising and falling events in an independent sample, report the numbers in each class and repeat with one event per observing date. This avoids choosing a new rate cutoff. A second test could fit components at different trial dispersion measures and check whether the direction of the contrast persists."
)
n.sub("8   Data and reproducibility")
n.para(
    "The accompanying package [6] includes the two source tables, all 340 multicomponent event summaries, the per-channel endpoint sums and gate counts needed for the 112 comparisons, SHA-256 manifests, and the source for this paper. The compact archive stores all three window choices and channel indices. Changing the windows requires the upstream HDF5 files. Their URLs and individual checksums are recorded in the replay package."
)
n.para(
    "Run <font name='Courier' size='10'>python replay.py data</font> and <font name='Courier' size='10'>python channels.py</font> in the study folder with Python 3.13 and the pinned dependencies. Both tables were reproduced byte for byte. An independent implementation regroups the catalog by event ID using decimal timestamps. The full replay also reads all 112 original dynamic spectra. No random simulation enters the reported conditional fractions."
)
n.sub("Credits and references")
n.caption(
    "We credit the CHIME/FRB Collaboration and the Nançay observing team. OpenAI Codex conducted the literature search, acquisition, analysis, programming and writing under Aafi Khan Malek's direction. The study makes no claim to priority. This is an exploratory research note."
)
n.link(
    "[1] Allen Telescope Array observations of FRB 20220912A. MNRAS, doi:10.1093/mnras/stad3630.",
    "https://doi.org/10.1093/mnras/stad3630",
)
n.link(
    "[2] Burst pairs and frequency differences at short waiting times. arXiv:2412.04313.",
    "https://arxiv.org/abs/2412.04313",
)
n.link(
    "[3] CHIME voltage observations of burst morphology. doi:10.3847/1538-4357/ad59aa.",
    "https://doi.org/10.3847/1538-4357/ad59aa",
)
n.link(
    "[4] CHIME/FRB Collaboration. Catalog 2, release 20251231. doi:10.11570/25.0066.",
    "https://doi.org/10.11570/25.0066",
)
n.link(
    "[5] Nançay data from Konijn and Hewitt (2024). doi:10.5281/zenodo.13889738.",
    "https://doi.org/10.5281/zenodo.13889738",
)
n.link(
    "[6] Aafimalek/novel-discoveries, PR 47. Data, source, checks and replay instructions.",
    "https://github.com/Aafimalek/novel-discoveries/pull/47",
)
n.save()
