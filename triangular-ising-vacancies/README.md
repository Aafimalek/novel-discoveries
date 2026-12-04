# Three and four vacancies in the triangular Ising antiferromagnet

Three missing spins can have a joint energy cost even when each pair costs zero. Place them at the corners of an equilateral triangle two lattice spacings across. The three spins midway along its sides each prefer to oppose both of the others. With only two possible spin orientations, one of these demands must fail.

**Written proof.** In a nearest-neighbor, zero-field triangular Ising antiferromagnet on an L-by-L periodic rhombus, take L divisible by 3 and at least 9. For any set of at most three vacancies, the energy increase relative to the undiluted ground state is J per adjacent vacancy pair, plus 2J exactly when the three vacancies form the triangle described above. J is the positive bond coupling for spins of magnitude one. The proof constructs a minimizing spin assignment and gives a matching lower bound for every geometry. [LaTeX note](paper/three-vacancies.tex) · [Paper PDF](paper/three-vacancies.pdf)

For independent vacancy probability p, the disorder-averaged ground energy per original lattice site in units of J is −1 + 3p² + 4p³ through cubic order. This is a Taylor coefficient statement for each stated finite lattice. The proof supplies no uniform bound on the higher terms as lattice size grows.

## Four vacancies

The pair and triple costs predict the answer for every quartet except four shapes up to lattice symmetry. The irreducible correction is +2J for one shape and −2J for three shapes. The new positive case contains no side-two vacancy triangle. Counting orientations gives the quartic coefficient −12 in the mean ground energy per original site in units of J. The result applies to the same periodic lattice sizes as the three-vacancy theorem.

The general argument reduces the connected problem to 127 plane shapes. The program generates them, applies local energy lower bounds, and checks explicit spins attaining those bounds. For side nine, it independently minimizes the full Hamiltonian for all 127 shapes by periodic row transfer. The paper proves that disconnected arrangements have zero irreducible correction. This is a **computer-assisted classification** with a written reduction and reproducible computation. [Four-site derivation and coordinates](paper/four-vacancies.tex) · [Checker](four_vacancies.py) · [Spin witnesses](spin-patches.json) · [Check output](four-verification.txt)

## Reproduce the checks

Run in this directory with Python 3.13.17 and NumPy 2.5.5. The checker uses integer arithmetic, no random seeds and no external datasets.

~~~sh
python -m pip install numpy==2.5.5
python verify.py
python four_vacancies.py
sha256sum -c SHA256SUMS.txt
~~~

**Reproducible computation.** The checker constructs trial spin states, directly counts their bond energies, and tests every placement of up to three vacancies on two sizes, using translation symmetry. It separately sums the dilution coefficients and minimizes the unrestricted Hamiltonian for five 9×9 configurations using row transfer. The transfer calculation has access only to the hole coordinates and bond terms. It includes periodic closure in both directions. The general-size argument is a written proof. [Verification output](verification.txt)

| Periodic lattice | Three-site placements covered | Placements with the extra 2J cost |
|---|---:|---:|
| 9×9 | 85,320 | 162 |
| 12×12 | 487,344 | 288 |

## Prior work and priority

The follow-up examined publisher and repository records for both early papers. Access to the complete articles remains unresolved. [Full-text retrieval record](prior-work.md)

Blackman and colleagues constructed ground states for diluted lattices. Farach and colleagues studied dilution, local fields and entropy. Moessner and Sondhi derived an entropic interaction between two holes. Searches for three-hole, three-vacancy, dilute-limit energy and cluster results did not locate the full fixed-position theorem derived here. For the 1981 and 1988 papers the comparison used the published abstracts. Their full texts and the older literature remain material to a priority review. [Blackman et al. (1981)](https://doi.org/10.1088/0022-3719/14/4/014) · [Farach et al. (1988)](https://doi.org/10.1103/PhysRevB.37.5615) · [Moessner and Sondhi (2000)](https://arxiv.org/abs/cond-mat/0005309)

OpenAI Codex assisted with the derivation, prior-work search, computational checks and manuscript for Aafi Khan Malek. Compile the note twice with `pdflatex -halt-on-error three-vacancies.tex` in the paper directory.
