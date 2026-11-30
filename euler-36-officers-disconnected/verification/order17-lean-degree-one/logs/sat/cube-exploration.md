# Degree-one SAT exploration (2026-11-30/12-01, WSL, heavily shared machine)

Pins are `degone.py --pins` specs; thresholds `g.a.d` mean `freq(g,a) >= d`.

| Formula | Solver | Result |
|---|---|---|
| 122, unique leaf in group 0 (`-3.0.3,3.0.2,2.0.2,-1.0.2,0.1.2`) | kissat --plain | timeout 900 s |
| same | CaDiCaL 2.1.3 --lrat | UNSAT 212 s, LRAT 567 MB; lrat-trim: 25,096 core rows, 539,970 lemmas, ~52.8M hints |
| same, core re-solved | CaDiCaL --lrat | 23,603 core rows, 563,368 lemmas, ~50.3M hints (no gain) |
| 122, second leaf in group 0 (`...,-1.0.2,-0.1.2`) | kissat --plain | UNSAT 0.36 s |

march_cu depth-5 cubes on the 122 core: the decision variables are degree thresholds.
31 of 32 cubes need < 0.25M hints each; the cube
`3.1.3, 0.2.3, 2.1.3, -0.4.5, 1.2.3` (groups 2,3 all free labels at frequency 3; groups 0,1 at
most one frequency-two label) needs 56M hints alone. Inside it, depth-6 cubes again concentrate
on group 0 profile `(1,3,3,3,3,4)` (`0.1.3`): one cube 25M hints.

Tooling: `tools/cadrefute.sh` (CaDiCaL --lrat → lrat-trim → `mkcore.py` renumbered core → lrat-check),
`tools/cubesolve.py` (per-cube hint census).
