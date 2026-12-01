"""Complete a march_cu cube list to all leaves of a binary decision tree.

Usage: complete_tree.py CUBES.icnf [PREFIX lits...] > LEAVES.txt

march_cu omits leaves that look-ahead refuted. Every cube is a decision path
from the root, so the decision tree is determined by the cubes' prefixes; each
missing sibling of an inner-node child is emitted as an extra leaf so that the
output is exactly the leaf set of a complete tree (each needs its own proof).
Optional PREFIX literals are prepended to every leaf (an enclosing cube).
Output lines: "<lits> 0" in depth-first order; extra leaves end with "c missing".
"""
import sys


def main():
    prefix = tuple(int(x) for x in sys.argv[2:])
    cubes = []
    with open(sys.argv[1]) as f:
        for line in f:
            p = line.split()
            if not p:
                continue
            assert p[0] == "a" and p[-1] == "0", line
            cubes.append(tuple(int(x) for x in p[1:-1]))
    cubeset = set(cubes)
    assert len(cubeset) == len(cubes)
    branch = {}
    for c in cubes:
        for d in range(len(c)):
            if branch.setdefault(c[:d], abs(c[d])) != abs(c[d]):
                raise ValueError("inconsistent branching at %s" % (c[:d],))
    out = []

    def walk(p):
        if p in cubeset:
            assert p not in branch, "cube is also an inner node"
            out.append((p, False))
            return
        if p not in branch:
            out.append((p, True))
            return
        x = branch[p]
        walk(p + (x,))
        walk(p + (-x,))

    walk(())
    for c, missing in out:
        print(" ".join(map(str, prefix + c)), "0", "c missing" if missing else "")
    print("leaves %d, missing %d" % (len(out), sum(m for _, m in out)), file=sys.stderr)


if __name__ == "__main__":
    main()
