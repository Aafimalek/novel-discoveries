# Mesh sensitivity and validation of the CuCl phase comparison at 300 K

**Status.** Reproducible third-order calculation and audit of available higher-order validation data.

The directional mesh comparison also has a [two-page manuscript](cucl-directional-transport.pdf) with [LaTeX source](cucl-directional-transport.tex). Build it from this directory with `python build_cucl_paper_table.py` and `tectonic cucl-directional-transport.tex`. `python build_cucl_paper_table.py --check` verifies the checked-in table against the paired tensor results.

## Abstract

We compared the zincblende and wurtzite phases of CuCl using matched published PBE force sets with the same relaxation-time transport approximation and nonanalytic treatment. At the finest grids, the zincblende trace mean is 30.0% higher. Refining the grid reduces the apparent wurtzite c-axis advantage from 14.9% to 1.3%. An independent structural audit of the two publicly released 300 K higher-order calculations found cubic zincblende in both. The published bulk heat-transport measurements and the fourth-order data therefore provide a benchmark for one phase. The phase ordering for real samples remains unresolved.

## Calculation

We computed the lattice conductivity tensor at 300 K using Phono3py 4.13.0 with third-order phonon scattering. The coarse sequence used three mesh tiers with and without natural-isotope scattering. The new runs use the 21×21×21 zincblende and 21×21×12 wurtzite meshes with natural-isotope scattering. The number of wurtzite points along the third direction is smaller to reflect its different reciprocal lattice. The two mesh families are only approximate matches in reciprocal-space resolution. Conductivities are in W/(m·K).

| Zincblende mesh | Wurtzite mesh | Zincblende trace mean | Wurtzite trace mean | Wurtzite c-axis |
| --- | --- | ---: | ---: | ---: |
| 9×9×9 | 9×9×6 | 0.7938 | 0.7812 | 1.1678 |
| 13×13×13 | 13×13×8 | 1.0929 | 0.9367 | 1.2293 |
| 17×17×17 | 17×17×10 | 1.4331 | 1.2137 | 1.6463 |
| 21×21×21 | 21×21×12 | 1.5151 | 1.1651 | 1.5350 |

At the finest pair, zincblende's trace mean is **30.0% higher** and wurtzite's axial value is **1.3% higher**. The axial margin was **14.9%** on the preceding mesh. Refining the grid increased the cubic conductivity by **5.7%** and decreased the hexagonal axial conductivity by **6.8%**. These changes are larger than the final axial difference. The two finest pairs favor the cubic phase in the trace average, while the directional comparison is effectively unresolved at this mesh resolution. All seven paired calculations, including the three isotope-free pairs, are in the accompanying comparison table.

The finer grids extend the published-force replay. The original 2015 table's isotope-free change between RTA and a direct solution does not transfer to a robust phase reversal in this check. [2015 transport comparison](https://arxiv.org/html/1501.00691) · [NIMS zincblende inputs](https://mdr.nims.go.jp/datasets/60a364ab-7f09-415e-8fc6-dfa77c9a7136) · [NIMS wurtzite inputs](https://mdr.nims.go.jp/datasets/2e9f0bce-0a6d-42d0-8e0e-54bcb8e9ec97?locale=en)

## Isolating one mesh direction

Holding the first two mesh dimensions fixed at 17, we increased wurtzite's sampling along the third reciprocal direction from 10 to 12. A fresh natural-isotope-only repeat of the 17×17×10 case gave 1.6469 W/(m·K) along the c-axis, a 0.032% change from the original run. The 17×17×12 case gave 1.8258 W/(m·K), an increase of 10.9% from the repeat. Both calculations use the same force data, approximation, backend, isotope treatment and 300 K temperature. The worker-thread settings differed between the runs. The change is about eight times the 1.3% directional margin at the finest matched pair. This additional comparison identifies the direction along which changing mesh sampling substantially affects the result.

## Independent validation evidence

Kundu, Knoop, and Abrikosov report substantial four-phonon corrections for cubic CuCl. Their Table I reports 4.75 W/(m·K) using three-phonon scattering and 0.76 W/(m·K) with four-phonon scattering at 300 K in their setup. The corrected value with thermal expansion is 0.88 W/(m·K). Their force model, exchange-correlation functional, and transport workflow differ from the present replay, so these numbers establish the scale of the model dependence.

We downloaded their geometry and force archive and independently classified both `infile.ucposcar` files using spglib. Both have space group 216, F-43m, and two atoms in the supplied primitive cell. This covers the fixed-volume and thermally expanded calculation inputs. The article's cited cubic CuCl conductivity measurements use a polycrystalline sample under pressure. Diffraction and growth studies place bulk wurtzite CuCl in a high-temperature phase field. A direct room-temperature bulk benchmark for the wurtzite calculation requires additional evidence. [Higher-order paper](https://doi.org/10.1103/8p6y-fsmh) · [Released geometries and forces](https://doi.org/10.5281/zenodo.17601091) · [Cubic CuCl heat transport](https://doi.org/10.1103/PhysRevB.26.1873) · [CuCl diffraction](https://www.sciencedirect.com/science/article/abs/pii/S0167273888800523)

The mesh comparison and validation audit are a reproducible benchmark. A physical ranking requires a converged, matched higher-order treatment of both phases, including selection of a temperature and sample geometry at which the comparison is meaningful.

## Replay

Python 3.13.17, Phono3py 4.13.0 with its Rust backend, NumPy 2.5.5, and spglib 2.8.0. The base replay note gives the archived NIMS force-data URLs. All downloaded and derived results have SHA-256 records. The denser runs took 922 s for zincblende and 1,608 s for wurtzite while sharing a local CPU.

```powershell
$env:OMP_NUM_THREADS = '2'
$env:RAYON_NUM_THREADS = '3'
$env:OPENBLAS_NUM_THREADS = '1'
python cucl_transport_replay.py zincblende zincblende.yaml.xz zincblende-21-natural.json --mesh 21 21 21 --isotopes natural
python cucl_transport_replay.py wurtzite wurtzite.yaml.xz wurtzite-21-natural.json --mesh 21 21 12 --isotopes natural
curl.exe -fLSs https://zenodo.org/records/17601091/files/CuCl_data.tar.gz -o kundu-cucl-data.tar.gz
python audit_cucl_validation_archive.py kundu-cucl-data.tar.gz kundu-cucl-phase-audit.json
python check_cucl_phase_comparison.py zincblende-rta.json wurtzite-rta.json zincblende-21-natural.json wurtzite-21-natural.json kundu-cucl-phase-audit.json --output cucl-mesh-comparison.json
$env:OMP_NUM_THREADS = '1'
$env:RAYON_NUM_THREADS = '2'
python cucl_transport_replay.py wurtzite wurtzite.yaml.xz wurtzite-17x17x10-natural-repeat.json --mesh 17 17 10 --isotopes natural
$env:OMP_NUM_THREADS = '2'
$env:RAYON_NUM_THREADS = '5'
python cucl_transport_replay.py wurtzite wurtzite.yaml.xz wurtzite-17x17x12-natural.json --mesh 17 17 12 --isotopes natural
python compare_cucl_axial_sampling.py zincblende-rta.json wurtzite-rta.json wurtzite-17x17x10-natural-repeat.json wurtzite-17x17x12-natural.json --output cucl-axial-sampling.json
```

The final checker verifies tensor trace arithmetic, crystal symmetry, and seven matched calculation settings. It also prints the finest natural-isotope trace averages and wurtzite c-axis component.

OpenAI Codex acquired the inputs, ran the phase comparison, verified the saved evidence, and drafted the note.

## Directional crossover at 300 K

For a uniaxial tensor with basal conductivity k_a and axial conductivity k_c, heat conduction along a direction at angle θ to the c-axis is k_a + (k_c − k_a) cos²θ. Equating this expression to the cubic zincblende conductivity gives the crossover. The conventional trace average is (2 k_a + k_c)/3. This direction average does not model grain boundaries or the effective conductivity of a particular polycrystal.

On the 21³ cubic grid, comparing with the two tested hexagonal axial samplings gives crossovers at **23.73°** and **26.36°** from the wurtzite c-axis. Thus wurtzite wins near its axis for these specific 300 K PBEsol calculations. Zincblende wins most directions and has the larger trace average. Across uniformly distributed directions, the axial cones favor wurtzite for about 8.5% and 10.4% of directions. This states precisely how the directional and trace orderings coexist.

The next calculation uses 23³ zincblende points and 23 × 23 × 14 wurtzite points. Zincblende gives 2.27774 W/(m K) in all directions. Wurtzite gives 1.38901 in the basal plane, 2.32026 along the c-axis, and 1.69943 as its trace average. The zincblende trace advantage grows from 26.6% on the preceding pair to 34.0%. The wurtzite axial advantage falls from 8.8% to 1.9%. Its favorable cone shrinks to **12.34°** from the axis, or **2.31%** of uniformly distributed directions. The two fine pairs preserve the signs of both rankings, with sizable mesh sensitivity in the axial margin. Neither pair establishes axial convergence. The new cubic and hexagonal runs took 520 and 1,114 seconds, respectively.

We then held the cubic result and the wurtzite in-plane mesh fixed and changed the number of wurtzite axial points from 14 to 15. The axial conductivity falls from 2.32026 to **2.27216 W/(m K)**, which is **0.245% below** the cubic value. With this mesh, zincblende is higher in every direction. The wurtzite trace average falls to 1.66251 W/(m K), and the cubic trace advantage is **37.0%**. The controlled change therefore reverses the axial ordering while preserving the trace ordering in the tested fine cases. The 15-point run took 1,369 seconds. This small reversed margin still requires mesh convergence and a phase-matched physical check.

Neutron diffraction characterized hexagonal β-CuCl at 683 K. The 300 K comparison here evaluates two specified force-data structures at a common temperature. Comparable experimental transport and converged higher-order calculations for both phases are still needed to establish a physical ranking. [Neutron diffraction](https://www.sciencedirect.com/science/article/abs/pii/S0167273888800523)

```powershell
python cucl_transport_replay.py zincblende zincblende-pbesol.yaml.xz zincblende-pbesol-23.replay.json --mesh 23 23 23 --isotopes natural --force-set PBEsol
python cucl_transport_replay.py wurtzite wurtzite-pbesol.yaml.xz wurtzite-pbesol-23.replay.json --mesh 23 23 14 --isotopes natural --force-set PBEsol
python cucl_transport_replay.py wurtzite wurtzite-pbesol.yaml.xz wurtzite-pbesol-23x23x15.replay.json --mesh 23 23 15 --isotopes natural --force-set PBEsol
python cucl_directional_crossover.py cucl-directional.replay.json --pair zincblende-pbesol-21.json wurtzite-pbesol-21x21x12.json --pair zincblende-pbesol-21.json wurtzite-pbesol-21.json --pair zincblende-pbesol-23.replay.json wurtzite-pbesol-23.replay.json --pair zincblende-pbesol-23.replay.json wurtzite-pbesol-23x23x15.replay.json
python verify_cucl_directional_crossover.py
```
