#!/usr/bin/env python3
"""Generate the Lean data modules for Heule's 510-vertex graph.

  python3 gen_lean_510.py VTX EDGE OUTDIR

Recomputes the exact points and the complete unit-pair list with the
independent replay in ../six-chromatic-search, re-creates the 4-colouring CNF
(and checks its SHA-256 against the solver input), and writes
  G510Points.lean          : the 510 exact points as Tower [3,5,11] pairs
  G510EdgesNN.lean         : edge shards, each with a `decide +kernel` unit check
  G510Edges.lean           : the concatenated edge list and its all-unit theorem
  core.cnf                 : the CNF (byte-identical to the solver input)
"""
import hashlib, os, sys
from fractions import Fraction as Q
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "six-chromatic-search"))
import exact_graph as EG

CNF_SHA = "402a62b9e2c4fabdecf8668d9df85f41c2011f2e3b17697cfa424d82ae8723e9"
SHARD = 250


def q(x):
    x = Q(x)
    if x.denominator == 1:
        return "(%d)" % x.numerator
    return "(%d/%d)" % (x.numerator, x.denominator)


def tower(x):
    # x = sum c_r sqrt r, r | 3*5*11. Tower [3,5,11] = A + B*sqrt3, A,B in Tower [5,11], ...
    def c(a, b, cc):
        return x.get((3 if a else 1) * (5 if b else 1) * (11 if cc else 1), 0)
    assert set(x) <= {1, 3, 5, 11, 15, 33, 55, 165}
    t11 = lambda a, b: "t11 %s %s" % (q(c(a, b, 0)), q(c(a, b, 1)))
    t511 = lambda a: "t511 (%s) (%s)" % (t11(a, 0), t11(a, 1))
    return "t3511 (%s) (%s)" % (t511(0), t511(1))


def main():
    vtx, edge, out = sys.argv[1:4]
    os.makedirs(out, exist_ok=True)
    pts = EG.load_points(vtx)
    edges, near, _ = EG.unit_pairs(pts)
    listed = set()
    for line in open(edge):
        p = line.split()
        if p and p[0] == "e":
            i, j = int(p[1]) - 1, int(p[2]) - 1
            listed.add((min(i, j), max(i, j)))
    assert listed == set(edges) and len(edges) == 2504
    n, k = len(pts), 4
    seed = EG.find_clique_seed(n, edges, k)
    assert seed == [0, 3, 4]
    cnf = EG.cnf_text(n, edges, k, [(v, c) for c, v in enumerate(seed)])
    assert hashlib.sha256(cnf.encode()).hexdigest() == CNF_SHA
    open(os.path.join(out, "core.cnf"), "w", newline="\n").write(cnf)
    hdr = "import RadicalTower\n\nnamespace HN.G510\nopen PlaneColouring\n\n"
    L = [hdr,
         "def t11 (a b : ℚ) : Tower [11] := (a, b)\n",
         "def t511 (a b : Tower [11]) : Tower [5,11] := (a, b)\n",
         "def t3511 (a b : Tower [5,11]) : Tower [3,5,11] := (a, b)\n\n",
         "/-- The 510 exact points, in the upstream vertex order. -/\n",
         "def ptsList : List (TowerPoint [3,5,11]) := [\n"]
    L.append(",\n".join("  (%s,\n   %s)" % (tower(x), tower(y)) for x, y in pts))
    L.append("]\n\ndef pt (i : Fin 510) : TowerPoint [3,5,11] :=\n"
             "  ptsList.getD i.val (Tower.zero _, Tower.zero _)\n\n"
             "theorem ptsList_length : ptsList.length = 510 := by decide +kernel\n\nend HN.G510\n")
    open(os.path.join(out, "G510Points.lean"), "w", newline="\n").write("".join(L))
    shards = [edges[s:s + SHARD] for s in range(0, len(edges), SHARD)]
    names = []
    for si, sh in enumerate(shards):
        nm = "G510Edges%02d" % si
        names.append(nm)
        body = ["import G510Points\n\nnamespace HN.G510\nopen PlaneColouring\n\n",
                "def edges%02d : List (Fin 510 × Fin 510) := [\n  " % si,
                ",\n  ".join("(%d, %d)" % e for e in sh), "]\n\n",
                "theorem edges%02d_unit :\n    edges%02d.all (fun e => towerUnitTest [3,5,11] (pt e.1) (pt e.2)) = true := by\n"
                "  decide +kernel\n\nend HN.G510\n" % (si, si)]
        open(os.path.join(out, nm + ".lean"), "w", newline="\n").write("".join(body))
    cat = " ++ ".join("edges%02d" % i for i in range(len(shards)))
    body = ["".join("import %s\n" % nm for nm in names),
            "\nnamespace HN.G510\nopen PlaneColouring\n\n",
            "/-- The complete list of exact unit pairs (2,504 edges), in replay order. -/\n",
            "def edges : List (Fin 510 × Fin 510) := %s\n\n" % cat,
            "theorem edges_unit : ∀ e ∈ edges, towerUnitTest [3,5,11] (pt e.1) (pt e.2) = true := by\n",
            "  intro e he\n",
            "  have h : edges.all (fun e => towerUnitTest [3,5,11] (pt e.1) (pt e.2)) = true := by\n",
            "    simp only [edges, List.all_append, %s, Bool.and_self]\n" % ", ".join("edges%02d_unit" % i for i in range(len(shards))),
            "  exact List.all_eq_true.mp h e he\n\n",
            "theorem edges_length : edges.length = 2504 := by decide +kernel\n\nend HN.G510\n"]
    open(os.path.join(out, "G510Edges.lean"), "w", newline="\n").write("".join(body))
    print("points", n, "edges", len(edges), "shards", len(shards), "cnf sha256", CNF_SHA)


if __name__ == "__main__":
    main()
