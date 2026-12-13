# Aftershocks and relative relocation of the 2026 Mw 5.0 Santa Monica Bay sequence

**Field:** seismology. **Status:** reproducible computation. The analysis plan ([`PLAN.md`](PLAN.md)) was committed (`3bbfccf`) before any aftershock waveform was scanned, any wide-network pick was downloaded or any event was relocated. Twelve later deviations are listed there. Deviation 9 is a bug fix made after a first decision output had been seen.

This continues the [foreshock study](../README.md) of the 28 November 2026 Mw 5.0 earthquake under Santa Monica Bay. Its results are unchanged: the parent folder's files and checks are frozen.

## Findings

1. **217 detections match no catalogued event, almost all below magnitude 1.5.**
   - From 1 h to 13.2 days after the mainshock, the unchanged template-matching detector made 382 detections. They are not relocated. Templates come from the 3 km source volume, but a detection can lie somewhat outside it.
   - 165 detections match a catalogued event by time: 125 in the volume and 40 elsewhere.
   - The other 217 match no ComCat event within 10 km (±2 s) or 150 km (±5 s). Of these, 152 are below M1.0, 64 are M1.0–1.5 and one is above M1.5.
   - Time-reversed templates give 3 false alarms in the window.
   - Only 3 of the 217 fall within 60 s after a catalogued M ≥ 2.5 event, so coda re-triggers are rare.
   - At the stricter 12 × MAD, where the time-reversed templates give none, 101 detections still match no catalogued event.
   - With leave-one-out templates, the detector recovers 123 of the 131 catalogued aftershocks in the volume.
2. **The aftershocks decay with p = 1.04 ± 0.08.**
   - This is the Omori–Utsu exponent for the 226 detections at or above M1.0, fitted from 1 h.
   - The catalogued events above M2.0 give 1.13 ± 0.17.
   - Detections in the first hours have a higher median magnitude, so the detector is less complete early on. A post hoc fit starting at 6 h gives p = 1.12 ± 0.21.
3. **The relocation cannot discriminate the fault plane.** The rule was fixed in advance. HypoDD relocated 232 catalogued events using 135,578 catalogue and 24,293 waveform-correlation differential times, at the damping the pre-registered rule selects (150, condition number 57).
   - At that damping the relocated aftershocks do not form a plane: planarity is 0.45, against a limit of 0.25.
   - The best-fit plane is 43° from the north-east-dipping nodal plane and 47° from the south-dipping one.
   - The 61 jackknife and bootstrap replicates split 11% / 89% between the two planes.
   - The second velocity model points to the other plane.
   - Four of the five pre-registered conditions fail. Only the synthetic recovery test passes: it recovers either plane to within 3.3°, which shows that the network geometry could discriminate with ideal data.
4. **The relocated geometry depends on the damping and the iteration count, so the cloud's shape is not a result.** These sensitivity tests were not pre-registered (figure below).
   - Light damping (20) collapses the aftershocks into a thin sheet dipping about 23° toward the north-east.
   - Heavy damping (300) leaves them near the catalogue's own cloud, which is steep and closest to the south-dipping plane (strike 92°, dip 72°).
   - The rule's damping (150) lies in between, and there the cloud is diffuse.
   - With three times as many iterations, damping 150 moves toward the low-damping sheet (strike 327°, dip 15°, planarity 0.28). Damping 300 stays catalogue-like (92°/71°). Convergence was not established.
   - Before a bug fix (deviation 9), the rule had been applied at damping 20 and also returned "cannot discriminate", for a different reason: a NE-dipping sheet at 298°/23°, 28.8° from the nodal plane.
5. **Suggestive only: the mainshock may lie about 1 km below the M3.2 foreshock.** This is post hoc, and the mainshock is located by its picks alone.
   - The separation is 1.13 km, with a replicate range of 0.77–1.23 km.
   - It changes little with damping (1.27 km at damping 20) or when the mainshock's S picks are removed (1.15 km).
   - The mainshock's relocated origin time moved by −0.21 s, the largest shift among all relocated events. That signals a depth–origin-time trade-off.
   - The replicate range does not include pick bias on a magnitude-5 event.

![Relocation versus damping](fig_relocation.png)

## Part A: Aftershock scan

Window A runs from 28 November 18:30:29 UTC (1 h after the mainshock) to 12 December 00:00 UTC. It uses the parent detector unchanged: the same 101 templates, 8 stations, 2–8 Hz band and 9 × MAD threshold. [All numbers](aftershock_results.json)

| Threshold | Detections | Time-reversed |
| --- | ---: | ---: |
| 8 × MAD | 515 | 61 |
| **9 × MAD (primary)** | **382** | **3** |
| 12 × MAD | 257 | 0 |

| Detections matched by origin time (not pre-registered) | Count |
| --- | ---: |
| A catalogued event in the 3 km, 8–20 km source volume, within 2 s | 125 |
| Another catalogued event within 10 km, within 2 s | 36 |
| A catalogued event within 150 km, within 5 s | 4 |
| **No catalogued event** | **217** |

| Hours after the mainshock | Detections | Catalogued in volume | Catalogued within 10 km | Median magnitude, detections / volume catalogue |
| --- | ---: | ---: | ---: | --- |
| 1–6 | 108 | 43 | 52 | 1.25 / 1.97 |
| 6–24 | 113 | 39 | 45 | 0.97 / 1.83 |
| 24–72 | 74 | 26 | 45 | 1.18 / 1.75 |
| 72–318 | 87 | 23 | 54 | 1.25 / 1.90 |

**Fit details.**

- The Omori–Utsu fits start at 1 h. The offset c is not resolved, so only p is reported. The first bin's higher median magnitude points to early incompleteness. A post hoc fit from 6 h gives p = 1.12 ± 0.21 from 154 detections.
- The pre-registered b-values are 0.58 ± 0.03 for the detections (Mc 1.0) and 0.75 ± 0.11 for the catalogue (Mc 2.0). They are not comparable and are not interpreted. The detections use template-relative magnitudes, and the completeness levels differ.
- The pre-registered clipping flag (7.5 × 10⁶ counts) marks the M4.5 and M3.95 templates. Its 24-bit premise was wrong, since these BH channels reach 1.08 × 10⁷ counts. No window is flat-topped. The largest peak ground velocity is 1.7 cm/s. Each flagged template is the best match for one detection only.

![Aftershocks](fig_aftershocks.png)

## Part B: Relocation

| Quantity | Value |
| --- | --- |
| Events, picks | 233 catalogued events within 6 km of the mainshock (20 November – 12 December), with 18,197 SCEDC picks at 116 stations within 100 km. The largest azimuthal gap is 112°, toward the open sea to the west-southwest. San Clemente Island (SCI2) adds only 16 observations, so the effective gap, from Catalina (CIA) to CHK, is about 121° |
| Catalogue differential times | 135,578 from `ph2dt` (MAXSEP 3 km), linking 2,881 pairs |
| Correlation differential times | 24,293 at CC ≥ 0.70 on 100 sample/s data, 1.5–15 Hz. Triplet closure: median 1.1 ms (P) and 1.9 ms (S). The mainshock is excluded |
| HypoDD | Commit `fb40407`, 1D Hadley–Kanamori model, 4 × 4 iterations, damping 150 by the pre-registered rule (condition number 57) |
| Clusters | 223 events in the main cluster, plus a separate 9-event cluster (deviation 1) |
| Final residuals, HypoDD summary (after its cutoffs) | 116 ms catalogue, 7 ms correlation |
| Final residuals, independent recomputation on all data (median absolute / RMS) | Correlation P 9.6 / 39 ms (from 56 / 90 at catalogue locations). Correlation S 18.5 / 65 ms (from 92 / 146). Catalogue P 59 / 173 ms (from 77 / 168) |

| Decision-rule condition | Result |
| --- | --- |
| Synthetic recovery discriminates (both planes within 25°) | yes: 2.2° and 3.3° |
| Planarity ≤ 0.25, weighted and unweighted | **no**: 0.45 and 0.88 |
| Angle to the closer nodal plane ≤ 25° | **no**: 42.7° (NP_NE), 47.3° (NP_S) |
| ≥ 95% of the 61 replicates closer to the same plane | **no**: 11% NP_NE, 89% NP_S |
| Second velocity model agrees | **no**: it is closest to NP_S (92°/72°) |
| **Decision** | **Cannot discriminate** |

The reference mechanism is the preferred CI moment tensor (Mw 5.01). Its nodal planes, computed here from the tensor, are NP_NE 312.9°/50.9° and NP_S 95.0°/45.8°. The same calculation reproduces the published USGS nodal planes. A random plane falls within 25° of a given nodal plane about 9% of the time.

Checks that were not pre-registered:

| Check | Result |
| --- | --- |
| Synthetic test with the wrong velocity model (basin model for the data, primary model for the inversion) | Both planes recovered (1.3°, 2.9°) |
| Synthetic test at the independently measured noise level | Both planes recovered (2.6°, 3.0°) |
| Smooth-gradient velocity model | Strike 6.6°, dip 14.7°, planarity 0.30 |
| Damping 20 / 40 / 70 / 100 / 150 / 300 | Dip direction and dip of the best plane: 28°/23°, 36°/20°, 48°/17°, 62°/17°, 100°/19° (planarity 0.45), 182°/72° |
| Three times as many iterations | Damping 150: 327°/15°, planarity 0.28. Damping 300: 92°/71°, planarity 0.19 |
| Near-mainshock subset (deviation 8, exploratory) | 92°/71°, 25.4° from NP_S |
| Relocated depths near the 5.5 and 16 km interfaces | Depths span 9.3–16.3 km. Two of 223 events lie within 0.5 km of 16 km and none near 5.5 km, so there is no pile-up |

The synthetic tests pass and the real data do not. So the network geometry is not the limit. Inconsistencies in the real data are, together with the damping's pull toward the catalogue starting positions: 3D velocity structure under the Los Angeles basin, pick errors, or an aftershock zone that is not one plane. An aftershock cloud need not mark the rupture plane, and the moment tensor's nodal planes carry no stated uncertainty here. No fault is named. Absolute positions keep the catalogue's offshore bias.

## Verification

The verifier [`verify_sequence.py`](verify_sequence.py) uses only NumPy and the standard library. It shares no code with the pipeline, and it runs in CI:

```text
[A1] 79 file hashes checked
[A2] 385 aftershock detections recomputed from snippets
[A3] 6 association tables reproduced
[A4] aftershock statistics recomputed; unmatched 217 (9 x MAD), 101 (12 x MAD)
[B1] 400 cross-correlation measurements recomputed
[B2] residuals recomputed with independent travel times
[B3] plane fit, replicates, refits and decision recomputed: cannot discriminate
ALL CHECKS PASSED
```

It recomputes:

- every aftershock detection, from stored snippets;
- the association and all Part A statistics, including an own Omori optimiser;
- 400 randomly chosen correlation measurements, from stored waveform windows;
- the residuals of the 159,848 committed differential times between relocated events, at catalogue and relocated positions, with separately written layered travel times and great-circle distances;
- the main plane fit, the replicate agreement, the decision, and the mainshock-to-M3.2 distance;
- the second-model, synthetic, damping-sensitivity and convergence refits, from the committed `hypoDD.reloc` files;
- the detection-to-catalogue match table and the coda and 12 × MAD counts.

## Reproduce

Requirements:

- Python 3.13 with the parent's [`requirements.txt`](../requirements.txt);
- HypoDD built in WSL Ubuntu from [github.com/fwaldhauser/HypoDD](https://github.com/fwaldhauser/HypoDD) at commit `fb40407fb768cbdc23a11e27bc841f5d4a98abb7`;
- GNU Fortran 16.2.0 from conda-forge, via micromamba.

Build with `make FC=gfortran FFLAGS="-O2 -std=legacy -fno-automatic -I../../include"` in `src/hypoDD` and `src/ph2dt`. The resulting binaries have these SHA-256 hashes:

- `hypoDD`: `a3ef5ab9797d7396d8304f8c16fcba867234f2c8f78f27d968fcc672a8926bad`
- `ph2dt`: `92089a7f2506b15d83b0cf57466cd0fa88dcb3f657da7f760fdcdd9bca9e2dc8`

This build reproduces the repository's `examples/example1/hypoDD.reloc` exactly (0 m difference).

```sh
python fetch_seq.py catalog && python fetch_seq.py regional && python fetch_seq.py stations
python fetch_seq.py picks && python fetch_seq.py days && python fetch_seq.py events
python aftershocks.py scan && python aftershocks.py exact
python aftershock_analyze.py clipping && python aftershock_analyze.py aftershock_results.json
python reloc.py prep && python reloc.py cc && python reloc.py main
python reloc_analyze.py noise && python reloc.py synthetic && python reloc.py resample && python reloc.py extra && python reloc.py converge
python reloc_analyze.py all && python collect_outputs.py && python make_figures.py
python verify_sequence.py
```

The catalogue and pick queries return the live catalogue, so skip them to reproduce these numbers from the frozen copies. `data/manifest_seq.json` records the URL, retrieval time and SHA-256 of every response and waveform file. The raw waveforms (`cache/`) and the HypoDD run directories (`runs/`) are not committed. The inputs and outputs the verifier needs are in `data/`.

## Credit and AI disclosure

Anthropic Claude (Opus 5.5, in Claude Code) wrote the plan and the code, retrieved the data, built HypoDD, ran the analyses and checks, and drafted this report, under the direction of [Aafi Khan Malek](https://github.com/Aafimalek). Data come from the Southern California Seismic Network ([doi:10.7914/SN/CI](https://doi.org/10.7914/SN/CI)) via the SCEDC ([doi:10.7909/C3WD3xH1](https://doi.org/10.7909/C3WD3xH1)), and the catalogue from USGS ANSS ComCat. HypoDD is by F. Waldhauser (Waldhauser and Ellsworth, 2000, *BSSA* 90, 1353–1368).
