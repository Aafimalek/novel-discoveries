"""Sanity test: the 'diamond' (two unit triangles sharing an edge) forces its
tips (distance sqrt3) equal in every 3-colouring; the Moser spindle is not
3-colourable."""
import ring, forced_pairs as FP
from fractions import Fraction as Q
P = [ring.from_field(z) for z in [
    ({}, {}), ({1: Q(1)}, {}), ({1: Q(1, 2)}, {3: Q(1, 2)}), ({1: Q(1, 2)}, {3: Q(-1, 2)})]]
E, _ = ring.unit_edges(P)
print("diamond edges", E)
print(FP.analyse(P, E, 3, 5, 3.0))
print(FP.analyse(P, E, 4, 5, 3.0))
