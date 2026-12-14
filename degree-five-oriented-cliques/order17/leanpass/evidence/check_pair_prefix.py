"""Compare every Lean-emitted pair clause with the base generator's DIMACS."""

import argparse
import hashlib
from pathlib import Path

from cases import cases
from rawcnf import encode
from solve import make


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean_dimacs", type=Path)
    args = parser.parse_args()
    source = make(1, next(cases(1)), 1)
    prefix, sep, _ = source.partition("(assert ((_ pbeq 5 ")
    if not sep or prefix.count("(assert ") != 2 * 136:
        raise ValueError("unexpected base assertion order")
    nvar, clauses = encode(prefix)
    expected = (f"p cnf {nvar} {len(clauses)}\n" +
                "".join(" ".join(map(str, [*c, 0])) + "\n" for c in clauses)).encode()
    got = args.lean_dimacs.read_bytes()
    if got != expected:
        raise ValueError("Lean DIMACS differs from rawcnf.encode")
    print(f"{len(clauses)} clauses, {nvar} variables, SHA-256 {hashlib.sha256(got).hexdigest()}")


if __name__ == "__main__":
    main()
