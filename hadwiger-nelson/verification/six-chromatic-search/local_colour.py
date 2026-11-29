#!/usr/bin/env python3
"""Build a named exact graph, try to k-colour it with TabuCol, write and check a witness.

  local_colour.py NAME K ITERS SEED WITNESS.json.gz
"""
import subprocess, sys, time
import ring, graphs as G

name, k, iters, seed, out = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4], sys.argv[5]
t0 = time.time()
P = G.build(name)
E, near = ring.unit_edges(P)
print("graph %s: %d points, %d exact unit edges, near-misses %d, sha %s" % (name, len(P), len(E), near, G.digest(P, E)[:16]), flush=True)
gpath = "/var/tmp/claude-hn/%s.edge" % name
with open(gpath, "w") as f:
    f.write("p edge %d %d\n" % (len(P), len(E)))
    for i, j in E:
        f.write("e %d %d\n" % (i + 1, j + 1))
cpath = gpath + ".col%s" % k
r = subprocess.run(["nice", "-n", "10", "/var/tmp/claude-hn/tabucol", gpath, str(k), iters, seed, cpath], capture_output=True, text=True)
print(r.stdout.strip(), "exit", r.returncode, "(%.1fs)" % (time.time() - t0), flush=True)
if r.returncode == 10:
    col = [int(x) for x in open(cpath)]
    assert all(col[i] != col[j] for i, j in E)
    G.write_witness(out, P, col, k)
    print("witness written", out)
