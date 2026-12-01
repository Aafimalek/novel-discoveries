"""Compose cube refutations into one LRAT refutation of the unchanged parent.

Usage:
  compose_lrat.py PARENT.cnf TREE.txt OUT.lrat

TREE.txt has one leaf per line:
  lrat <path-to-lrat> <lit> <lit> ... 0      leaf refuted by an LRAT for
                                            PARENT + unit rows <lit> (appended
                                            in this order after the parent rows)
  rup <lit> <lit> ... 0                      leaf whose negated cube follows from
                                            PARENT by unit propagation

The cubes must be exactly the leaves of a complete binary decision tree: every
cube is a root-to-leaf sequence of decisions, and a node branching on variable x
has both children. The program checks this, then emits:

1. for every leaf cube c, the clause (not c) together with all lifted lemmas of
   its LRAT; each lemma C of the cube proof becomes C OR (not c), whose RUP hint
   chain is recomputed by unit propagation over the given hints, so references
   to the appended unit rows disappear;
2. for every inner node with prefix P branching on x, the RUP clause (not P)
   from the children clauses (not P or not x) and (not P or x);
3. finally the empty clause.

All learned clauses get fresh increasing IDs above the parent row count.
Deletion lines of the input proofs are dropped for parent rows (later leaves
need them) and the lemmas of each leaf are deleted once its final clause is
derived. The output is an ordinary LRAT refutation of PARENT only; it must be
checked independently (lrat-check, or the Lean checker). RAT steps, extension variables and steps without hints
are rejected; run Kissat with --factor=false so its proofs avoid them.
"""
import gzip
import sys


def read_cnf(path):
    with open(path, "rb") as f:
        header = f.readline().split()
        assert header[:2] == [b"p", b"cnf"], header
        nv, nc = int(header[2]), int(header[3])
        rows = []
        for line in f:
            lits = [int(x) for x in line.split()]
            if not lits:
                continue
            assert lits[-1] == 0
            rows.append(tuple(lits[:-1]))
    assert len(rows) == nc, (len(rows), nc)
    return nv, rows


class Composer:
    def __init__(self, nvars, parent_rows, out):
        self.nvars = nvars
        self.db = {i + 1: c for i, c in enumerate(parent_rows)}
        self.nparent = len(parent_rows)
        self.next_id = self.nparent + 1
        self.out = out
        self.lemmas_written = 0

    def emit(self, lits, hints):
        cid = self.next_id
        self.next_id += 1
        self.db[cid] = tuple(lits)
        self.out.write(" ".join(map(str, [cid, *lits, 0, *hints, 0])) + "\n")
        self.lemmas_written += 1
        return cid

    def delete(self, ids):
        ids = [i for i in ids if i > self.nparent]
        if ids:
            for i in ids:
                del self.db[i]
            self.out.write(" ".join(map(str, [self.next_id - 1, "d", *ids, 0])) + "\n")

    def rup_hints(self, clause, candidates):
        """Recompute a RUP hint chain for clause using candidate IDs in order.

        Returns the hints that are unit or falsified when processed in order; a
        satisfied candidate is skipped. Raises if no conflict is reached."""
        val = {}
        for l in clause:
            val[-l] = True
            val[l] = False
        hints = []
        for cid in candidates:
            c = self.db[cid]
            unassigned = []
            sat = False
            for l in c:
                v = val.get(l)
                if v is True:
                    sat = True
                    break
                if v is None:
                    unassigned.append(l)
            if sat:
                continue
            if not unassigned:
                hints.append(cid)
                return hints
            if len(unassigned) == 1:
                u = unassigned[0]
                val[u] = True
                val[-u] = False
                hints.append(cid)
                continue
            raise ValueError("hint %d is neither unit nor falsified" % cid)
        raise ValueError("no conflict for lifted clause %s" % (clause,))

    def rup_by_search(self, clause):
        """Find a RUP proof of clause from the parent rows by unit propagation."""
        val = {}
        reason = {}
        trail = []
        for l in clause:
            val[-l] = True
            val[l] = False
        # watch-free naive propagation; used only for small leaf clauses
        changed = True
        order = []
        while changed:
            changed = False
            for cid in range(1, self.nparent + 1):
                c = self.db[cid]
                unassigned = []
                sat = False
                for l in c:
                    v = val.get(l)
                    if v is True:
                        sat = True
                        break
                    if v is None:
                        unassigned.append(l)
                if sat:
                    continue
                if not unassigned:
                    order.append(cid)
                    return order
                if len(unassigned) == 1:
                    u = unassigned[0]
                    val[u] = True
                    val[-u] = False
                    order.append(cid)
                    changed = True
        raise ValueError("leaf %s is not RUP from the parent" % (clause,))

    def add_leaf_lrat(self, path, cube):
        neg = [-l for l in cube]
        k = len(cube)
        unit_ids = set(range(self.nparent + 1, self.nparent + k + 1))
        idmap = {}
        mine = []
        final = None
        opener = gzip.open if path.endswith(".gz") else open
        with opener(path, "rt") as f:
            for line in f:
                parts = line.split()
                if not parts:
                    continue
                if parts[1] == "d":
                    old = [int(x) for x in parts[2:-1]]
                    gone = [idmap.pop(i) for i in old if i in idmap]
                    for g in gone:
                        mine.remove(g)
                    self.delete(gone)
                    continue
                nums = [int(x) for x in parts]
                cid = nums[0]
                z = nums.index(0, 1)
                lits = nums[1:z]
                hints = nums[z + 1:-1]
                assert nums[-1] == 0
                if any(h < 0 for h in hints) or (lits and not hints):
                    raise ValueError("RAT/extension step %d not supported" % cid)
                if any(abs(l) > self.nvars for l in lits):
                    raise ValueError("step %d uses a variable beyond the header" % cid)
                lifted = list(dict.fromkeys(lits + neg))
                if any(-l in lifted for l in lifted):
                    raise ValueError("lifted lemma %d is tautological" % cid)
                cand = []
                for h in hints:
                    if h in unit_ids:
                        continue
                    cand.append(h if h <= self.nparent else idmap[h])
                new = self.emit(lifted, self.rup_hints(lifted, cand))
                idmap[cid] = new
                mine.append(new)
                if not lits:
                    final = new
                    break
        if final is None:
            raise ValueError("%s does not derive the empty clause" % path)
        mine.remove(final)
        self.delete(mine)
        return final


def main():
    parent, tree, outp = sys.argv[1:4]
    nv, rows = read_cnf(parent)
    leaves = []
    with open(tree) as f:
        for line in f:
            parts = line.split()
            if not parts:
                continue
            if parts[0] == "lrat":
                lits = [int(x) for x in parts[2:]]
                kind, path = "lrat", parts[1]
            elif parts[0] == "rup":
                lits = [int(x) for x in parts[1:]]
                kind, path = "rup", None
            else:
                raise ValueError(line)
            assert lits[-1] == 0
            cube = tuple(lits[:-1])
            assert len({abs(l) for l in cube}) == len(cube)
            assert all(0 < abs(l) <= nv for l in cube)
            leaves.append((cube, kind, path))
    # Check the cubes are exactly the leaves of a complete decision tree.
    cubes = {c for c, _, _ in leaves}
    assert len(cubes) == len(leaves), "duplicate cube"
    branch = {}
    for c in cubes:
        for d in range(len(c)):
            p, x = c[:d], abs(c[d])
            if branch.setdefault(p, x) != x:
                raise ValueError("prefix %s branches on two variables" % (p,))
    for p, x in branch.items():
        for child in (p + (x,), p + (-x,)):
            if child not in cubes and child not in branch:
                raise ValueError("missing subtree %s" % (child,))
            if child in cubes and child in branch:
                raise ValueError("cube %s is also an inner node" % (child,))
    if () not in branch and () not in cubes:
        raise ValueError("empty tree")
    with open(outp, "w") as out:
        comp = Composer(nv, rows, out)
        node = {}
        for cube, kind, path in leaves:
            neg = [-l for l in cube]
            if kind == "rup":
                node[cube] = comp.emit(neg, comp.rup_by_search(neg))
            else:
                node[cube] = comp.add_leaf_lrat(path, cube)
        for p in sorted(branch, key=len, reverse=True):
            x = branch[p]
            a, b = node.pop(p + (-x,)), node.pop(p + (x,))
            neg = [-l for l in p]
            node[p] = comp.emit(neg, comp.rup_hints(neg, [a, b]))
            comp.delete([a, b])
        assert list(node) == [()]
        assert comp.db[node[()]] == ()
    print("composed %d leaves, %d inner nodes, %d lemmas, final id %d"
          % (len(leaves), len(branch), comp.lemmas_written, node[()]))


if __name__ == "__main__":
    main()
