"""Build the strongest balanced sixth-label split measured in the pinned pilot."""
from argparse import ArgumentParser
from collections import defaultdict
from hashlib import sha256
from pathlib import Path

from verify_pentad import N, append_units, verify
from verify_tree import read_paths, verify_paths


PILOT_SHA = "f40460394d0643bfc0eb17ce0a11e0ebf9964637afef60eef5698c7209b54b3b"


def select(pilot):
    raw = pilot.read_bytes()
    if sha256(raw).hexdigest() != PILOT_SHA:
        raise ValueError("pilot results do not match their pinned digest")
    parent_sizes = {}
    sides = defaultdict(dict)
    for line in raw.decode("ascii").splitlines():
        name, count, state, *_ = line.split()
        fields = name.split(":")
        if state != "open":
            continue
        key = tuple(fields[:2])
        if len(fields) == 2:
            parent_sizes[key] = int(count)
        else:
            literal = int(fields[2])
            sides[key, abs(literal)][literal] = int(count)
    candidates = []
    for (key, var), counts in sides.items():
        if counts.keys() != {-var, var}:
            raise ValueError("signed branches do not pair")
        gain = min(counts.values()) - parent_sizes[key]
        candidates.append((gain, min(counts.values()), key, var))
    if len(candidates) != 400:
        raise ValueError("unexpected number of candidate splits")
    gain, _, key, var = max(candidates)
    return key, var, gain, parent_sizes[key], sides[key, var]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("target", type=Path)
    parser.add_argument("pentad", type=Path)
    parser.add_argument("pilot", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    (bits, index), var, gain, base_size, sizes = select(args.pilot)
    manifest = verify(args.target, args.pentad)
    cube = next(c for c in manifest["cubes"] if c["bits"] == bits)
    leaf = cube["leaves"][int(index) - 1]
    if leaf["rup_hints"] is not None or any(abs(x) == var for x in cube["root"] + leaf["path"]):
        raise ValueError("split is not a new decision on an open leaf")
    args.output.mkdir()
    paths = args.output / "sibling-paths.txt"
    paths.write_bytes(f"{-var} 0\n{var} 0\n".encode("ascii"))
    depth, internal = verify_paths(read_paths(paths, N))
    assert (depth, internal) == (1, 1)
    print(f"Leaf {bits}:{index}, variable {var}; minimum incremental propagation {gain}.")
    print(f"Parent propagation {base_size}; signed propagation {sizes}.")
    root = (args.pentad / f"cube-{bits}.cnf").read_bytes()
    for tag, suffix in (("base", ()), ("negative", (-var,)), ("positive", (var,))):
        data = append_units(root, (*leaf["path"], *suffix))
        output = args.output / f"{tag}.cnf"
        output.write_bytes(data)
        print(f"{sha256(data).hexdigest()}  {output.name}")


if __name__ == "__main__":
    main()
