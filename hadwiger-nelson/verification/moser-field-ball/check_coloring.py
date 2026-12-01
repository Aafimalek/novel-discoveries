#!/usr/bin/env python3
"""Solver-independent check: rebuild the exact graph and verify a colouring
read from a DIMACS model (v-lines or bare literals)."""
import subprocess, sys, json, re
k, colors, model = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
out = subprocess.run([sys.executable, "ball.py", "--k", str(k), "--graph", "graph.tmp.json"], capture_output=True, text=True, check=True).stdout
g = json.load(open("graph.tmp.json")); n = len(g["points"]); E = g["edges"]
lits = [int(x) for x in re.findall(r"-?\d+", open(model).read()) if int(x) > 0]
col = [None] * n
for l in lits:
    v, c = divmod(l - 1, colors)
    if v < n and col[v] is None: col[v] = c
assert all(c is not None for c in col), "uncoloured vertex"
bad = sum(col[i] == col[j] for i, j in E)
print(out.strip()); print(f"K={k}: {n} vertices, {len(E)} exact unit edges, {colors} colours, monochromatic edges = {bad}")
sizes = [col.count(c) for c in range(colors)]; print("class sizes", sizes)
assert bad == 0; print("PROPER COLOURING VERIFIED")
