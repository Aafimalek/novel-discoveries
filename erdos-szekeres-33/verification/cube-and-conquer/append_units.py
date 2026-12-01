"""Write PARENT plus signed unit rows: append_units.py PARENT OUT lit [lit ...].

The parent rows are copied byte-for-byte in order; only the header row count
changes and one unit row per literal is appended at the end.
"""
import sys

def main():
    parent, out, lits = sys.argv[1], sys.argv[2], [int(x) for x in sys.argv[3:]]
    with open(parent, "rb") as f:
        header = f.readline()
        body = f.read()
    p, cnf, nv, nc = header.split()
    assert p == b"p" and cnf == b"cnf"
    assert all(0 < abs(l) <= int(nv) for l in lits)
    with open(out, "wb") as g:
        g.write(b"p cnf %d %d\n" % (int(nv), int(nc) + len(lits)))
        g.write(body)
        assert body.endswith(b"\n")
        for l in lits:
            g.write(b"%d 0\n" % l)

if __name__ == "__main__":
    main()
