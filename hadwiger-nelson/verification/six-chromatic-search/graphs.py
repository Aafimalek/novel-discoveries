#!/usr/bin/env python3
"""Exact point-set builders (int 16-tuples, see ring.py)."""
import hashlib, json
import ring, exact_graph as EG
import qfield as F

CNP = "/var/tmp/claude-tools/cnp-sat"


def load_vtx(path):
    return [ring.from_field(p) for p in EG.load_points(path)]


def dedup(points):
    seen = {}
    for p in points:
        seen.setdefault(p, len(seen))
    return list(seen)


def minkowski(A, B):
    return dedup([ring.addp(a, b) for a in A for b in B])


def rotate(points, z):
    """multiply every point by the exact unit complex number z (qfield pair)."""
    out = []
    for p in points:
        f = ring.to_field(p)
        out.append(ring.from_field(ring.cmul(f, z)))
    return out


def ball(dirs, K):
    pts = {tuple([0] * 16)}
    frontier = list(pts)
    for _ in range(K):
        nxt = []
        for p in frontier:
            for d in dirs:
                q = ring.addp(p, d)
                if q not in pts:
                    pts.add(q)
                    nxt.append(q)
        frontier = nxt
    return sorted(pts)


def edge_directions(points, edges):
    ds = set()
    for i, j in edges:
        d = ring.subp(points[j], points[i])
        ds.add(d)
        ds.add(tuple(-x for x in d))
    return sorted(ds)


def digest(points, edges):
    h = hashlib.sha256()
    h.update(json.dumps([points, sorted(edges)]).encode())
    return h.hexdigest()


def hexwheel():
    return [tuple([0] * 16)] + [ring.direction(2 * a, 0, 0) for a in range(6)]


def build(name):
    """Named exact point sets used in the searches."""
    import ring
    g510 = load_vtx(CNP + "/vtx/510.vtx")
    if name == "g510":
        return g510
    if name == "g510+hex":
        return minkowski(g510, hexwheel())
    if name.startswith("ball510-"):
        E0, _ = ring.unit_edges(g510)
        return ball(edge_directions(g510, E0), int(name.split("-")[1]))
    if name.startswith("g510-minus-"):      # delete one vertex (4-colour calibration)
        v = int(name.split("-")[2])
        return g510[:v] + g510[v + 1:]
    if name == "g510+g510":
        return minkowski(g510, g510)
    if name.startswith("rot510-"):          # union of rotations w3s^b w4s^c g510, |b|,|c| <= B
        B = int(name.split("-")[1])
        out = []
        for b in range(-B, B + 1):
            for c in range(-B, B + 1):
                z = ring.cmul(ring.cpow(ring.W3S, b), ring.cpow(ring.W4S, c))
                out += rotate(g510, z)
        return dedup(out)
    if name.startswith("mink510-"):         # (g510 + g510) within radius R of the origin
        R = float(name.split("-")[1])
        fl = [ring.flt(p) for p in g510]
        near = [p for p, (x, y) in zip(g510, fl) if x * x + y * y <= R * R + 1e-9]
        S = minkowski(g510, near)
        return [p for p in S if sum(t * t for t in ring.flt(p)) <= (R + 0.0) ** 2 * 4 + 1e-9]
    raise ValueError(name)


def write_witness(path, points, colours, k):
    import gzip, ring
    pts_json = [[{str(r): str(v) for r, v in part.items()} for part in ring.to_field(p)] for p in points]
    with gzip.open(path, "wt") as fh:
        json.dump({"k": k, "points": pts_json, "colours": colours}, fh)
