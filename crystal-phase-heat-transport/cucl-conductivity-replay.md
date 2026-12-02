# Conductivity of the two CuCl phases at 300 K

**Status.** Reproducible first-principles replay of the lattice contribution. The calculation uses published PBE displacements and forces, the relaxation-time approximation, and nonanalytic corrections. It tests sensitivity to the Brillouin-zone mesh and natural-isotope scattering.

| Zincblende mesh | Wurtzite mesh | Isotope scattering | Zincblende | Wurtzite trace mean | Wurtzite c-axis |
| --- | --- | --- | ---: | ---: | ---: |
| 9×9×9 | 9×9×6 | Off | 0.796 | 0.802 | 1.225 |
| 9×9×9 | 9×9×6 | On | 0.794 | 0.781 | 1.168 |
| 13×13×13 | 13×13×8 | Off | 1.253 | 0.945 | 1.240 |
| 13×13×13 | 13×13×8 | On | 1.093 | 0.937 | 1.229 |
| 17×17×17 | 17×17×10 | Off | 1.459 | 1.233 | 1.683 |
| 17×17×17 | 17×17×10 | On | 1.433 | 1.214 | 1.646 |

Conductivities are in W/(m·K). Zincblende is cubic. Its three principal components are equal to the trace mean. The number of samples along the third mesh direction is smaller for wurtzite to reflect its different reciprocal lattice. The mesh tiers are approximate comparisons in reciprocal-space resolution.

The finer sampled meshes favor zincblende on the trace mean. At the finest pair, zincblende averages about 18% higher, while the wurtzite c-axis is about 15% higher than zincblende, with and without natural isotopes. The intermediate isotope-free pair gives almost equal axial conductivities, and both phases still change substantially with mesh. This makes the directional ordering sensitive to resolution. The result narrows the candidate and leaves the physical phase ranking open.

The replay is independent of the 2015 table extraction. It reuses published force inputs and does not compute new force constants from electronic structure. Earlier evidence already indicated c-axis advantages under several settings. This check does not establish a new reversal. A publishable comparison would need converged meshes, comparable treatments of fourth-order scattering and renormalization in both phases, and a matched physical benchmark. A published CuCl study establishes the importance of higher-order terms for the zincblende phase. [2015 phase comparison](https://arxiv.org/html/1501.00691) · [Revisiting thermal transport in CuCl](https://doi.org/10.1103/8p6y-fsmh)

## Replay

Use Python 3.13.17, Phono3py 4.13.0 and NumPy 2.5.5. The archive inputs contain displacements, forces and the long-range correction terms. [Zincblende data](https://mdr.nims.go.jp/datasets/60a364ab-7f09-415e-8fc6-dfa77c9a7136) · [Wurtzite data](https://mdr.nims.go.jp/datasets/2e9f0bce-0a6d-42d0-8e0e-54bcb8e9ec97?locale=en)

```powershell
curl.exe -fLSs https://mdr.nims.go.jp/filesets/ef4cf170-a61f-48ea-9ea5-62f0a4e5e75f/download -o zincblende.yaml.xz
curl.exe -fLSs https://mdr.nims.go.jp/filesets/49d266e9-5c0c-4eb2-a9d9-417779900b0b/download -o wurtzite.yaml.xz
python cucl_transport_replay.py zincblende zincblende.yaml.xz zincblende-rta.json
python cucl_transport_replay.py wurtzite wurtzite.yaml.xz wurtzite-rta.json
```

The zincblende input SHA-256 is `a15a8f3c027c4b90df480e28b1f78a77099c4885b5eddf2da8bc5478cdcdd339`. The wurtzite input SHA-256 is `c01de7d3ca1523fd240a44677cf49c74d0d18fde002d83a9f620ccef2f03f40a`. The outputs record the full tensors. The finest-grid isotope-on runs printed means of `1.4330799435160382` and `1.2136589637292434` W/(m·K).

OpenAI Codex collected the force data, ran and checked the conductivity replay, and drafted this note.
