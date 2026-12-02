# CuCl heat transport and coverage of validation data

**Status.** Reproducible calculation and archive audit.

The completed matched lattice-conductivity runs at 300 K use 9, 13, and 17 grid subdivisions along the first two reciprocal axes. At the finest completed pair, including natural-isotope scattering, zincblende averages 1.4331 W/(m·K) and wurtzite averages 1.2137 W/(m·K). The wurtzite c-axis component is 1.6463 W/(m·K). For zincblende alone, a 21×21×21 replay gives 1.5151 W/(m·K). The 5.7% change on the zincblende side makes resolution a substantive source of variation.

The higher-order archive released by Kundu, Knoop, and Abrikosov has two 300 K primitive-cell inputs. I identified both as cubic F-43m (space group 216), including their thermal-expansion variant. The paper reports a large change in cubic CuCl conductivity when fourth-order scattering is included. The available archive and the cited cubic polycrystal measurement provide a benchmark for that phase. A physical phase ranking calls for comparable evidence from wurtzite. [Higher-order study](https://doi.org/10.1103/8p6y-fsmh) · [Released geometry and force archive](https://doi.org/10.5281/zenodo.17601091) · [Cubic CuCl experiment](https://doi.org/10.1103/PhysRevB.26.1873)

Run the force-data replay as described in the README and use the pinned data linked there. To reproduce the independent structure audit, run:

```powershell
curl.exe -fLSs https://zenodo.org/records/17601091/files/CuCl_data.tar.gz -o kundu-cucl-data.tar.gz
python audit_cucl_validation_archive.py kundu-cucl-data.tar.gz kundu-cucl-phase-audit.json
```

OpenAI Codex verified the available phase inputs, ran the transport calculations and drafted the note.
