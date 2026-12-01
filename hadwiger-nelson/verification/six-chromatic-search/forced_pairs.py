#!/usr/bin/env python3
"""Search for colour-forcing pairs in a unit-distance graph.

For a graph G and k colours, a non-adjacent pair (u,v) is *forced equal* if
c(u)=c(v) in every proper k-colouring, and *forced different* if c(u)!=c(v) in
every one.  A forced-equal pair at distance d gives a (k+1)-chromatic graph by
rotating a copy of G about u so that v moves by exactly 1 (two copies of v at
unit distance, both coloured c(u)).  A forced-different pair at distance d is a
"d-edge gadget".

Method: draw diverse k-colourings (TabuCol local search with varying seeds,
falling back to Kissat), discard any relation violated by a sample, then decide
each survivor: c(u)!=c(v) is tested by adding the edge uv, c(u)=c(v) by
identifying u and v; TabuCol first, then Kissat (UNSAT = forcing; reported with
its CNF for independent proof checking).  Every colouring used is checked
against the edge list.
"""
import math, os, random, subprocess, tempfile
import ring

KISSAT = "/var/tmp/claude-tools/kissat/build/kissat"
TABU = "/var/tmp/claude-hn/tabucol"


def tabu(n, edges, k, seed, tmpdir, iters=20000000):
    g = os.path.join(tmpdir, "g%d.edge" % seed)
    c = g + ".col"
    with open(g, "w") as f:
        f.write("p edge %d %d\n" % (n, len(edges)))
        for i, j in edges:
            f.write("e %d %d\n" % (i + 1, j + 1))
    r = subprocess.run(["nice", "-n", "10", TABU, g, str(k), str(iters), str(seed), c], capture_output=True, text=True)
    os.unlink(g)
    if r.returncode != 10:
        return None
    col = [int(x) for x in open(c)]
    os.unlink(c)
    return col


def kissat(n, edges, k, seed, tmpdir, timeout):
    """colour list, None for UNSAT, 'timeout' otherwise."""
    path = os.path.join(tmpdir, "q%d.cnf" % seed)
    with open(path, "w") as f:
        f.write("p cnf %d %d\n" % (n * k, n + len(edges) * k))
        for v in range(n):
            f.write(" ".join(str(v * k + c + 1) for c in range(k)) + " 0\n")
        for i, j in edges:
            for c in range(k):
                f.write("-%d -%d 0\n" % (i * k + c + 1, j * k + c + 1))
    try:
        r = subprocess.run(["nice", "-n", "10", KISSAT, "-q", "--seed=%d" % seed, path],
                           capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return "timeout"
    finally:
        pass
    if r.returncode == 20:
        os.rename(path, path + ".unsat")
        return None
    os.unlink(path)
    assert r.returncode == 10, r.returncode
    val = set()
    for line in r.stdout.splitlines():
        if line.startswith("v"):
            val.update(int(x) for x in line.split()[1:] if int(x) > 0)
    return [min(c for c in range(k) if v * k + c + 1 in val) for v in range(n)]


def colour(n, edges, k, seed, tmpdir, timeout=600):
    col = tabu(n, edges, k, seed, tmpdir)
    if col is None:
        col = kissat(n, edges, k, seed, tmpdir, timeout)
    if isinstance(col, list):
        assert all(col[i] != col[j] for i, j in edges)
    return col


def analyse(points, edges, k, samples, maxdist, seed0=1, decide_limit=200, log=print, witness=None):
    n = len(points)
    adj = set(edges) | {(j, i) for i, j in edges}
    fl = [ring.flt(p) for p in points]
    grid = {}
    for i, (x, y) in enumerate(fl):
        grid.setdefault((math.floor(x / maxdist), math.floor(y / maxdist)), []).append(i)
    pairs = []
    for u, (x, y) in enumerate(fl):
        cx, cy = math.floor(x / maxdist), math.floor(y / maxdist)
        for gx in (cx - 1, cx, cx + 1):
            for gy in (cy - 1, cy, cy + 1):
                for v in grid.get((gx, gy), ()):
                    if v > u and (u, v) not in adj and math.dist(fl[u], fl[v]) <= maxdist:
                        pairs.append((u, v))
    tmp = tempfile.mkdtemp(dir="/var/tmp/claude-hn")
    cols = []
    eq = ne = None
    for s in range(samples):
        col = colour(n, edges, k, seed0 + s, tmp)
        if col is None:
            log("graph is not %d-colourable (Kissat UNSAT)" % k)
            return None
        if col == "timeout":
            log("sample %d: no colouring found (TabuCol failed, Kissat timeout)" % s)
            continue
        cols.append(col)
        if eq is None:
            eq = [p for p in pairs if col[p[0]] == col[p[1]]]
            ne = [p for p in pairs if col[p[0]] != col[p[1]]]
        else:
            eq = [p for p in eq if col[p[0]] == col[p[1]]]
            ne = [p for p in ne if col[p[0]] != col[p[1]]]
    if not cols:
        log("no colourings found; undecided")
        return "undecided"
    if witness:
        import graphs
        graphs.write_witness(witness, points, cols[0], k)
        log("wrote witness colouring %s" % witness)
    log("after %d samples: %d candidate forced-equal, %d candidate forced-different (of %d pairs within %.2f)"
        % (len(cols), len(eq), len(ne), len(pairs), maxdist))
    found = {"equal": [], "different": [], "undecided": []}
    s = seed0 + samples
    for kind in ("equal", "different"):
        todo = sorted(eq if kind == "equal" else ne, key=lambda p: -math.dist(fl[p[0]], fl[p[1]]))
        decided = 0
        while todo and decided < decide_limit:
            u, v = todo.pop()
            s += 1
            if kind == "equal":   # can they differ?  add edge uv
                col = colour(n, edges + [(u, v)], k, s, tmp)
            else:                 # can they agree?  identify v with u
                ren = lambda x: u if x == v else x
                e2 = [(ren(a), ren(b)) for a, b in edges]
                col = colour(n, e2, k, s, tmp)
                if isinstance(col, list):
                    col = list(col)
                    col[v] = col[u]
            decided += 1
            if col is None:
                found[kind].append((u, v))
                log("FORCED %s: %d %d dist %.6f (Kissat UNSAT; CNF kept in %s)" % (kind, u, v, math.dist(fl[u], fl[v]), tmp))
            elif col == "timeout":
                found["undecided"].append((kind, u, v))
            else:
                assert all(col[a] != col[b] for a, b in edges)
                cols.append(col)
                if kind == "equal":
                    todo = [(a, b) for a, b in todo if col[a] == col[b]]
                else:
                    todo = [(a, b) for a, b in todo if col[a] != col[b]]
        log("%s: decided %d, forced %d, left %d" % (kind, decided, len(found[kind]), len(todo)))
    return found
