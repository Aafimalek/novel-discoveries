"""Kernel-check one dependency core across separately imported Lean modules."""

import argparse
from contextlib import nullcontext
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


def proof_blocks(path, block_size):
    """Import only prior additions referenced by this block of a compact proof.

    The Lean command resolves each imported ID to its already checked
    theorem. Its type enforces the original formula and the exact clause.
    For proofs with deletions retain the original replay order.
    """
    with path.open("rb") as stream:
        lines = [line for line in stream if line.strip()]
    if any(line.split(None, 2)[1] == b"d" for line in lines):
        return
    prior = {}
    for first in range(0, len(lines), block_size):
        current = lines[first:first + block_size]
        needed = set()
        new = {}
        for line in current:
            fields = line.split()
            idx = int(fields[0])
            if idx in prior or idx in new or fields[-1] != b"0":
                raise ValueError(f"invalid proof addition {idx}")
            end = fields.index(b"0", 1)
            new[idx] = b" ".join(fields[:end + 1]) + b" 0\n"
            for hint in fields[end + 1:-1]:
                ref = abs(int(hint))
                if ref in prior:
                    needed.add(ref)
        if prior and not needed:
            # A nonzero offset tells the command to import the existing context.
            needed.add(next(iter(prior)))
        yield len(needed), b"".join(prior[i] for i in sorted(needed)) + b"".join(current)
        prior.update(new)


def check(cnf, lrat, name, block_size, raw=None, output=None):
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name):
        raise ValueError("invalid Lean theorem name")
    if block_size < 1:
        raise ValueError("block size must be positive")
    cnf, lrat = cnf.resolve(), lrat.resolve()
    with lrat.open() as proof:
        additions = sum(1 for line in proof if line.strip() and line.split(maxsplit=2)[1] != "d")
    if not additions:
        raise ValueError("empty proof")
    search_path = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    if output is not None:
        output = output.resolve()
        output.mkdir(parents=True, exist_ok=True)
    directory = nullcontext(str(output)) if output is not None else tempfile.TemporaryDirectory(
        prefix="order17-blocks-", dir=cnf.parent)
    with directory as tmp:
        build = Path(tmp)
        cnf_path = os.path.relpath(cnf, build).replace(os.sep, "/")
        lrat_path = os.path.relpath(lrat, build).replace(os.sep, "/")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, *search_path]))
        if raw is not None:
            raw_path = os.path.relpath(raw.resolve(), build).replace(os.sep, "/")
            ids = json.loads(cnf.with_name("input-ids.json").read_text())
            (build / f"{name}_ids.txt").write_text("\n".join(map(str, ids)), newline="\n")
        previous = "Order17KernelRup"
        blocks = proof_blocks(lrat, block_size)
        for idx, first in enumerate(range(0, additions, block_size)):
            stop = min(first + block_size, additions)
            module = f"Order17_{name}_Block{idx}"
            audit = f"#print axioms {name}\n" if stop == additions else ""
            block = next(blocks, None)
            offset = first
            if block is not None:
                offset, data = block
                lrat_path = f"{module}.lrat"
                (build / lrat_path).write_bytes(data)
            command = f"factored_order17_block {name} {offset} {offset + stop - first}"
            args = f'(include_str "{cnf_path}") (include_str "{lrat_path}")'
            if raw is not None and first == 0:
                command = f"factored_order17_raw {name} {stop}"
                args += f' (include_str "{raw_path}") (include_str "{name}_ids.txt")'
            src = (f"import {previous}\n\n"
                   "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n"
                   f"{command}\n  {args}\n{audit}")
            (build / f"{module}.lean").write_text(src, encoding="utf-8", newline="\n")
            print(f"Checking additions {first + 1} through {stop} of {additions}", flush=True)
            run = subprocess.run(["lean", "-j", "1", "-o", f"{module}.olean", str(build / f"{module}.lean")],
                                 cwd=build, env=env, check=True, text=True,
                                 stdout=subprocess.PIPE if audit else None)
            if audit:
                print(run.stdout, end="", flush=True)
                if f"'{name}' depends on axioms: [propext, Quot.sound]" not in run.stdout.splitlines():
                    raise ValueError(f"unexpected axiom audit for {name}")
            previous = module


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cnf", type=Path)
    parser.add_argument("lrat", type=Path)
    parser.add_argument("name")
    parser.add_argument("--block-size", type=int, default=750)
    parser.add_argument("--raw", type=Path, help="original DIMACS, with input-ids.json next to the compact CNF")
    parser.add_argument("--output", type=Path, help="keep named Lean modules for importing the theorem")
    args = parser.parse_args()
    check(args.cnf, args.lrat, args.name, args.block_size, args.raw, args.output)
