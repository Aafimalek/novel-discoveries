# The fastest frequency changes in FRB 20220912A all go down

[Research paper (PDF)](paper/frb-20220912a.pdf) | [LaTeX](paper/frb-20220912a.tex) | [Build instructions](paper/)

**Reproducible computation · exploratory radio astronomy**

CHIME recorded bursts from the same source whose components move in opposite directions in radio frequency. The surprising part is how unevenly the directions share the fastest changes. Across 56 eligible multi-component bursts of FRB 20220912A, **the 25 fastest first-to-last changes all fell in frequency**, on 21 different dates. All 15 rises were among the slower 31. The median absolute rate was 3.19 MHz/ms for falls and 0.80 MHz/ms for rises.

![All 56 bursts ranked by absolute change per millisecond, with 25 consecutive downward shifts at the fast end](rates.svg)

An endpoint rate compares the first and last fitted spectral peaks inside one catalog event. A long gap can separate physically distinct pulses. This analysis measures their order and spacing. It cannot tell whether emission swept continuously between them.

## Why this is interesting

The tendency of successive components to appear at lower frequencies is familiar. [The Allen Telescope Array study](https://doi.org/10.1093/mnras/stad3630) reported downward drift from this source. [Work on burst pairs](https://arxiv.org/abs/2412.04313) also found downward frequency differences over short waiting times. [The CHIME voltage study](https://doi.org/10.3847/1538-4357/ad59aa) documents a wider range of morphologies.

Here the question is whether **the size of the rate carries information about its direction within a single source**. An explanation that simply reverses some tracks at random, irrespective of speed, would have trouble accounting for the observed ordering. A mix of systematically falling tracks and more widely separated pulses with less ordered frequencies is one possible explanation. Selection by the telescope or component-fitting procedure could also matter. A useful future test is to compare the two median rates on new CHIME events with this exact selection, without choosing a dividing speed.

A search through 15 December 2026 for FRB 20220912A, CHIME Catalog 2, positive and negative drift rates, and upward sub-burst drift found no earlier report of this particular ordering. Priority and physical interpretation remain open. We examined several patterns, including component widths, frequency spacing, pulse timing, the contrast with apparent one-offs and alternative narrowband cuts. All comparisons here are exploratory.

## What survives the cuts?

The [event table](results/events.csv) retains all 340 multi-component events among 4,539 bursts in [CHIME/FRB Catalog 2](https://doi.org/10.11570/25.0066), release 20251231. We group by burst name, reject events carrying `excluded_flag` or `sidelobe_flag` on any component, select the exact `repeater_name` and sort by `mjd_400`. Subtract the first `peak_freq` from the last in MHz and divide by the elapsed time in milliseconds. Rank by absolute value. No cut on frequency slope, bandwidth or component count beyond two is needed for the main result.

| Selection | Rises | Falls | Median magnitude up / down (MHz/ms) | Fastest consecutive falls |
|---|---:|---:|---:|---:|
| Primary | 15 | 41 | 0.80 / 3.19 | 25 |
| Highest fit S/N per date | 13 | 29 | 0.53 / 2.75 | 17 |
| Exactly two components | 11 | 25 | 0.80 / 3.03 | 14 |
| Absolute shift at least 20 MHz | 10 | 34 | 1.08 / 4.37 | 24 |
| Endpoint gaps 5–60 ms | 11 | 33 | 0.95 / 3.97 | 21 |
| Keep flagged events too | 16 | 50 | 0.66 / 3.20 | 30 |
| 2022 only | 10 | 29 | 0.93 / 3.20 | 18 |
| 2023 only | 5 | 12 | 0.41 / 3.11 | 7 |

The run length counts falls faster than the fastest rise. There is no claim of a physical cutoff at 2.25 MHz/ms. For a check independent of that dividing line, [speed.py](speed.py) counts all ways to place the observed number of rise labels on the ordered magnitudes. The fraction with a rise rank sum as low as observed is 0.0001473, or 0.0003772 keeping the highest fit S/N per date. These are one-sided conditional comparisons under exchangeable signs. Repeated observations may be dependent. Neither number accounts for the full exploration.

**Dispersion check.** A change in dispersion measure (DM) shifts arrival times by different amounts at different frequencies. We calculate the signed DM adjustment that cancels each endpoint lag at the two fitted peak frequencies using the archive dispersion constant. The fastest event, FRB20221206A, needs only 1.22 reported DM errors to erase that lag. Requiring more than three errors leaves 24 consecutive falls, and requiring more than ten leaves 20. This sensitivity test holds the peaks fixed. A new fit could change component identities and the quoted errors need not capture systematic effects.

## A second pattern and an important control

In an exploratory narrowband subset we require `sp_run <= -100` on both endpoints. A more negative spectral running parameter gives a more sharply curved spectrum in [the catalog's model](https://arxiv.org/abs/2601.09399). Among 90 events from 28 repeating sources, **all nine rises came from FRB 20220912A**. It also supplied 25 falls. All 56 events from the other 27 sources fell. Removing peaks at the edges of the receiver band leaves 89 events from 27 sources, with the same nine rises. Relaxing the curvature magnitude to 70 gives nine of eleven rises from this source. Without a curvature filter it supplies 15 of 20 rises. Apparent one-offs also show rises (4 of 33 with the narrowband cut).

The concentration is sensitive to the comparison group. Only three of the 56 comparison events occurred on or after 12 September 2022. With the rise count fixed and labels shuffled across all 90 events, the exact chance of all rises landing on any one source is 0.0000743. Conditioning also on counts before and after that date gives **0.422**. The data do not distinguish a unique source effect from an observing-era effect. This is why the main comparison uses the same source throughout. Beam position can affect spectral shape, as discussed in [this study of CHIME grating lobes](https://arxiv.org/abs/2611.37042). This work does not identify hidden repeaters.

[The code](catalog.py) also checks concentration within fixed bins of delay (10 and 30 ms boundaries), frequency (100 MHz bins of midpoint), and component count (two versus more). The prefix check orders events by decreasing minimum endpoint curvature magnitude and measures the initial run of same-source rises, skipping falls and ties. It counts all placements of the observed rise labels giving a run at least as long for any source. None of these checks removes the epoch limitation.

## Telescope-data cross-check

For a direct test of spectral order, [spectra.py](spectra.py) opens all 56 target and 56 comparison [CHIME Stokes I dynamic spectra](https://www.canfar.net/storage/list/AstroDataCitationDOI/CISTI.CANFAR/25.0066/data/dynamic_spectra/data). It reads the measured intensity array and uses the published dispersion correction, quality masks, endpoint times and widths. It never reads the modeled intensities or uses the fitted peak frequencies to choose channels. This is a second measurement on the same observations. It shares timing choices with the catalog and cannot validate the choice of components independently.

For each endpoint, sum the samples within 1.5 fitted widths of the arrival time, with a 1 ms minimum half-window and a cap at 49% of the endpoint gap. Keep good channels valid throughout. For each low/high frequency pair multiply the early low signal by the late high signal and subtract the early high times the late low. Sum over all pairs. Positive values mean a shift in relative weight toward high frequencies. Uniformly scaling either pulse by a positive factor preserves this sign. A static spectral response alone cannot make two exactly proportional, noiseless pulses yield a nonzero contrast.

The [measurements](results/spectra.csv) include narrower and wider gates (1 and 2 fitted widths), plus separate even and odd channel calculations. Noise can give negative signal sums and the signed contrast has arbitrary scale. Only its direction is used. Clipping, overlap, scattering and the receiver band can all affect it.

The full-gate sign agrees on **105 of 112** spectra. All 25 fast drops have negative contrast at all three gate sizes. For the target, the main contrast is positive on 12 of 15 fitted rises (eight of nine narrowband rises) and negative on 38 of 41 falls. There is one disagreement among the 56 events from other sources. The seven discrepancies are FRB20211119D, FRB20221012C, FRB20221014D, FRB20221030C, FRB20221129A, FRB20221129B and FRB20230329C. A shift in relative spectral weight can differ from a shift of the fitted peak.

[Hewitt et al.'s Nançay data](https://doi.org/10.5281/zenodo.13889738) provide a separate comparison for the same source. Of 696 rows, the corrected drift column has 197 negative values and one positive value. The 498 empty entries are omitted. The [Nançay study](https://academic.oup.com/mnras/article/534/4/3331/7815195) uses a different band and drift measurement. It supports the existence of a directional imbalance but cannot independently test this endpoint ranking.

## Data available in this PR

The two source tables and the endpoint-channel measurements for all 112 spectra are under [data](data/). Run the following from this folder after installing the pinned requirements. Neither command downloads anything when the supplied files are intact.

```sh
python replay.py data
python channels.py
```

The compact archive preserves channel indices, full-window sample counts and the two endpoint sums per retained channel for each of the three windows. It reproduces [all spectral results](results/spectra.csv) including both interleaved-channel checks. The first command verifies the catalog and comparison rows. The second prints

```text
PASS: all 112 spectral rows reproduced byte for byte from the archived channel sums.
```

A different timing or masking choice requires the original HDF5 observations. Their public archive links are constructed in [replay.py](replay.py) and their exact hashes are in [inputs.sha256](inputs.sha256). To rebuild the compact product, run the full replay below and then `python channels.py --build ../frb-cache`. Redistribution of the complete telescope archive is outside this repository. The data remain credited to the [CHIME/FRB Collaboration](https://doi.org/10.11570/25.0066) and [Konijn and Hewitt](https://doi.org/10.5281/zenodo.13889738) under their original terms.

## Reproduce from the upstream archive

Run these commands from this folder with Python 3.13 and curl. Use an external cache directory with at least 2 GB free. For the small catalog check only the first two commands are needed.

```sh
sha256sum -c SHA256SUMS
python replay.py ../frb-cache
python -m pip install -r requirements.txt
python replay.py ../frb-cache --spectra
```

The scripts check downloaded bytes against [inputs.sha256](inputs.sha256), work offline with an intact cache, and compare regenerated tables and the chart byte for byte. [verify.py](verify.py) independently regroups the catalog by event ID with decimal timestamps and checks the exact probability routines against brute force on a tiny example. No random seeds are needed. The raw HDF5 inputs stay in the external cache. [Replay output](replay.txt) records the local versions and results.

OpenAI Codex did the literature search, data acquisition, analysis, code, figure and writing at Aafi Khan Malek's direction. The observations and published fits belong to their respective research teams. Please cite the CHIME/FRB Collaboration and Hewitt et al. when reusing their data. This result has not been independently peer reviewed.
