# Moser-field additive balls are 4-colourable (K ≤ 3)

This construction is new and differs from the characteristic-three residue lift. Directions are the 54
exact unit vectors w6^a · w1^b · w3^c with w6 = e^{iπ/3}, w1 = (5 + i√11)/6
(the Moser-spindle rotation arccos 5/6), w3 = (7 + i√15)/8, a ∈ 0..5 and b, c ∈ {−1, 0, 1}. The
point set is all sums of at most K directions. Coordinates are exact in Q(√3, √5, √11)
with Fraction coefficients over the radicands {1, 3, 5, 11, 15, 33, 55, 165}. Edges are
**all** unit-distance pairs. A float spatial hash finds the candidates, then every edge is
verified exactly (dx² + dy² = 1 in the field).

| K | points | exact unit edges | 4-colouring | checked |
|---|---:|---:|---|---|
| 2 | 1,459 | 5,868 | found by Kissat (exit 10, < 1 s) | solver-independent check, 0 monochromatic edges |
| 3 | 24,949 | 155,640 | found by Kissat (exit 10, 11 s) | solver-independent check, 0 monochromatic edges |

**Conclusion (computation, inconclusive for the plane).** These balls have chromatic number
at most 4. They do not improve the plane's lower bound of 5, and give nothing toward 6. A
first attempt joined only pairs whose difference was a generator direction and missed
other unit pairs (e.g. the spindle tip edge (1+w6)(1−w1)). It is superseded by the
all-pairs version above. The 5-colour CNF of K = 3 timed out at 900 s, which is irrelevant
given the verified 4-colouring.

Next step: larger K is too big for this encoding. Grow only the
neighbourhoods of spindle/tip configurations (de Grey-style "trimming"), or add
the √5-rotation w = e^{i arccos(1/4)}, then retest 5-colourability.

## Replay

```sh
python3 ball.py --k 3 --colors 4 --cnf k3-c4.cnf    # prints point/edge counts and CNF hash
kissat -q k3-c4.cnf > k3.out                          # Kissat 4.0.4 @ 8af8e56, exit 10
python3 check_coloring.py 3 4 k3.out                  # or the bundled k3-c4.model.gz (gunzip first)
```

CNF SHA-256 values (4 colours, origin fixed to colour 1): see `coloring-check.log` and the
`cnf sha256` line printed by `ball.py`.
