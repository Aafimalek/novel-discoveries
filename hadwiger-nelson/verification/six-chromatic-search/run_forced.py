#!/usr/bin/env python3
import argparse, sys, time
import ring, graphs as G, forced_pairs as FP

ap = argparse.ArgumentParser()
ap.add_argument("graph")
ap.add_argument("--k", type=int, default=5)
ap.add_argument("--samples", type=int, default=40)
ap.add_argument("--maxdist", type=float, default=2.0)
ap.add_argument("--decide", type=int, default=100)
ap.add_argument("--witness")
a = ap.parse_args()
t0 = time.time()
P = G.build(a.graph)
E, near = ring.unit_edges(P)
print("graph %s: %d points, %d exact unit edges, %d near-misses rejected, sha %s (%.1fs)"
      % (a.graph, len(P), len(E), near, G.digest(P, E)[:16], time.time() - t0), flush=True)
res = FP.analyse(P, E, a.k, a.samples, a.maxdist, decide_limit=a.decide, witness=a.witness, log=lambda s: print(s, flush=True))
print("result", res, "time %.1fs" % (time.time() - t0))
