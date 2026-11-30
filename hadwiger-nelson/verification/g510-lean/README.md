# G510 calibration and Lean replay

For the pinned Heule input, all **129,795** unordered point pairs were tested and exactly **2,504** are at unit distance. The 510 vertices are pairwise distinct. This is a solver-free computation, also used to generate the Lean data. The resulting ordered four-colour DIMACS file matches the existing refutation input byte for byte. The end-to-end Lean build is pending.

The coordinates are in the eight-element rational basis given by the products of distinct radicals from $\sqrt{3},\sqrt{5},\sqrt{11}$. These products are linearly independent because the three prime square classes are independent in the rational square-class group. Use integer coefficients over the common denominator 96. For each pair, first test the rational coefficient of the squared distance. Only 2,555 pairs pass. Test all seven remaining coefficients on these pairs by the exact product rule for the basis. The legacy traversal specifies only the order of the resulting exact edge set in the CNF.

## Reproduce

Use Python 3.14.4 or another compatible Python 3. From this directory, set `INPUTS` and `STAGE` to scratch directories. Download the two inputs from the pinned upstream commit with `curl`.

```sh
upstream=https://raw.githubusercontent.com/marijnheule/CNP-SAT/bb414955a6ef5f49f7df2b245b1e778aa67c068a
curl --fail --location "$upstream/vtx/510.vtx" -o "$INPUTS/510.vtx"
curl --fail --location "$upstream/edge/510.edge" -o "$INPUTS/510.edge"
python3 exact_g510.py "$INPUTS/510.vtx" "$INPUTS/510.edge" --cnf "$INPUTS/g510-4.cnf"
python3 gen_lean_510.py "$INPUTS/510.vtx" "$INPUTS/510.edge" "$STAGE"
cmp "$INPUTS/g510-4.cnf" "$STAGE/core.cnf"
```

`exact-geometry.log` records both input SHA-256 hashes and the hashes of the generated Lean files and DIMACS formula. The previous independent checks of the compressed four-colour refutation are recorded in [calibration.log](../six-chromatic-search/calibration-510/calibration.log).
