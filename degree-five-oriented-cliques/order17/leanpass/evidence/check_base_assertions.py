"""Check the full Lean base assertion stream against all 253 archived inputs."""

import argparse
import hashlib
from pathlib import Path

from cases import cases
from solve import make


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stream", type=Path)
    args = parser.parse_args()
    digest = hashlib.sha256()
    rows = assertions = 0
    with args.stream.open("rb") as stream:
        for side in (1, 2):
            for idx, row in enumerate(cases(side)):
                header = f"; row {side} {idx}\n".encode()
                if stream.readline() != header:
                    raise ValueError(f"incorrect row header at {(side, idx)}")
                digest.update(header)
                for line in make(side, row, 1).splitlines():
                    if not line.startswith("(assert "):
                        continue
                    expected = (line + "\n").encode()
                    actual = stream.readline()
                    if actual != expected:
                        raise ValueError(f"row {(side, idx)}, assertion {assertions}: {actual[:160]!r} != {expected[:160]!r}")
                    digest.update(actual)
                    assertions += 1
                rows += 1
        if stream.read(1) or rows != 253:
            raise ValueError("unexpected end of table")
    print(f"{rows} rows, {assertions} matching assertions, SHA-256 {digest.hexdigest()}")


if __name__ == "__main__":
    main()
