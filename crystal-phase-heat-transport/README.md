# Crystal phase and lattice thermal conductivity at 300 K

**Status:** Reproducible computation from published predictions. This audit compares 33 matched compounds. The reported reversals describe differences among calculation settings. A physical phase reversal would require matched independent evidence.

## Results

For each compound, compare wurtzite with zincblende in-plane, along the wurtzite c-axis, and using the conductivity tensor trace divided by three. A phase wins at the 10% threshold when its value exceeds the other phase's value by a factor of 1.10. The threshold is an effect-size screen. The input tables give values rounded to the displayed precision.

| Comparison | Zincblende wins all four settings | Wurtzite wins all four | Near tie in all four | Mixed winner and near tie | Reversal |
| --- | ---: | ---: | ---: | ---: | ---: |
| In-plane | 22 | 0 | 4 | 6 | 1 |
| c-axis | 22 | 2 | 3 | 5 | 1 |
| Trace average | 23 | 0 | 1 | 8 | 1 |

The four settings combine the relaxation-time approximation (RTA) and a direct solution of the linearized phonon Boltzmann transport equation (LBTE), with and without natural-isotope scattering. Across the three comparisons, exactly three compound–direction pairs reverse at the 10% threshold. None reverse at 20%.

| Candidate | Isotope setting | Wurtzite/zincblende, RTA | Wurtzite/zincblende, LBTE |
| --- | --- | ---: | ---: |
| GaN, in-plane | Scattering omitted | 1.108 | 0.810 |
| ZnO, c-axis | Natural-isotope scattering included | 1.103 | 0.888 |
| CuCl, trace average | Scattering omitted | 0.849 | 1.231 |

**CuCl is the strongest candidate for a follow-up across methods.** In the 2015 values, the trace average favors zincblende under RTA and favors wurtzite under isotope-free LBTE. With natural isotopes the LBTE ratio drops to 1.061, within the 10% near-tie band. The three later Wigner mean ratios range from 0.824 to 0.872 and favor zincblende. Togo's 2024 conventional calculation gives 0.873 and its polynomial-potential calculation gives 0.989, using the published tensor components. The later calculations give a useful comparison across methods. The Wigner set uses related PBE force data and reports scalar averages.

Directional CuCl is a different comparison. The 2015 c-axis ratio is above 1.10 in all four settings, and the 2024 c-axis ratios are approximately 1.208 and 1.323. The zincblende phase is cubic, so its axial components are equal. The evidence identifies CuCl as a useful test for a new directional calculation. A separate study already found that fourth-order phonon scattering and renormalized forces matter in zincblende CuCl. Establishing a phase-level result calls for the same treatment of both phases and a check of which phases can be measured under comparable conditions.

## Replay

The checker independently read all 66 LaTeX table rows and matched all 396 simulated conductivity entries to the arXiv HTML. It compared the three Wigner datasets at 300 K by compound and space group. Source hashes and per-compound values are recorded in phase-conductivity-results.json.

Use Python 3.13.17 with beautifulsoup4 4.15.0 and lxml 6.2.1. Download the inputs with the exact filenames below and run:

```powershell
python audit_phase_conductivity.py togo-chaput-tanaka-1501.00691.html togo-original-source.tar.gz phase-conductivity-results.json phonondb-gonze.json.gz phonondb-no-nac.json.gz phonondb-wang.json.gz
```

- [togo-chaput-tanaka-1501.00691.html](https://arxiv.org/html/1501.00691) and [togo-original-source.tar.gz](https://arxiv.org/src/1501.00691v1) provide Tables III and IV.
- [phonondb-gonze.json.gz](https://raw.githubusercontent.com/MPA2suite/k_SRME/d4cf9c56c2618335ec664a0bc4033c4ce801b47a/data/kappas_phononDB_PBE_NAC-Gonze.json.gz), [phonondb-no-nac.json.gz](https://raw.githubusercontent.com/MPA2suite/k_SRME/d4cf9c56c2618335ec664a0bc4033c4ce801b47a/data/kappas_phononDB_PBE_noNAC.json.gz), and [phonondb-wang.json.gz](https://raw.githubusercontent.com/MPA2suite/k_SRME/d4cf9c56c2618335ec664a0bc4033c4ce801b47a/data/kappas_phononDB_PBE_NAC-Wang.json.gz) provide the later Wigner calculations.
- The 2024 comparison uses Table III. [On-the-fly training of polynomial machine learning potentials in computing lattice thermal conductivity](https://doi.org/10.1063/5.0211296)
- The fourth-order result is a zincblende study. [Revisiting thermal transport in CuCl](https://doi.org/10.1103/8p6y-fsmh)

OpenAI Codex gathered the sources, wrote and ran the audit, and drafted this note.

See the [CuCl conductivity replay](cucl-conductivity-replay.md) for the additional mesh and isotope checks.

The [validation research note](paper/cucl-thermal-transport.md) compares the mesh calculations and audits the independent higher-order structure archive.

The [PBEsol force-data comparison](cucl-conductivity-replay.md#force-dataset-comparison-for-cucl) favors wurtzite on two coarser mesh tiers and zincblende on the finest completed tier. The calculated ranking is sensitive to mesh size.

A [one-axis mesh check](cucl-conductivity-replay.md#axial-mesh-control-on-the-finest-pbesol-tier) confirms the trace-average lead for zincblende and the c-axis lead for wurtzite in both variants of the finest PBEsol calculation.
