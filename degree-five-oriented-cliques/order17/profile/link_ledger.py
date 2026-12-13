"""Build a kernel proof for one indexed formula from its factored raw RUP proof.

Run under lake env after lake build. No solver result or output of the
trace exporter is taken on trust. A wrong clause, state or address makes
a kernel declaration fail to typecheck.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def declarations(index, steps, raw, share=None):
    """Quote the proposed trace and return one check per transition."""
    n = len(steps)
    body = [f"""def program : Program := programAt {index}
def names0 : Input → Option Nat := fun _ => none
noncomputable def blocks0 : BlocksCNF := [[[positiveConstant]]]
theorem snap0 : Snapshot program 0 1 names0 blocks0 := initial_snapshot program
trace_refl programLen : program.length = {n}
"""]
    donor, skip = share or (None, 0)
    if share and (not 0 <= donor < 299 or donor == index or not 0 < skip < n):
        raise ValueError("invalid source index or prefix length")
    checks, joins = [], []
    variables, count = map(int, raw[0].split()[2:])
    if raw[1] != "1 0" or count != len(raw) - 1:
        raise ValueError("invalid constant or clause count")
    addresses = [(n, 0)]
    prev, old = 1, "names0"
    for i, line in enumerate(steps):
        after, size, *pairs = line.split()
        after, size = int(after), int(size)
        start = 1 + len(addresses)
        addresses.extend((n-1-i, j) for j in reversed(range(size)))
        if i < skip:
            prev = after
            if pairs:
                old = f"names{i+1}"
            if i + 1 == skip:
                if old != "names0":
                    body.append(f"def {old} := Trace{donor}.{old}\n")
                body.append(f"""noncomputable def blocks{skip} := Trace{donor}.blocks{skip}
trace_refl common : program.take {skip} = Trace{donor}.program.take {skip}
theorem snap{skip} : Snapshot program {skip} {prev} {old} blocks{skip} :=
  reuse_snapshot Trace{donor}.snap{skip} common
""")
            continue
        expr = old
        for pair in pairs:
            key, val = pair.split("=")
            key = "Input." + key.replace("_", " ")
            expr = f"setAt ({expr}) ({key}) (some {int(val)})"
        new = old
        if pairs:
            new = f"names{i+1}"
            body.append(f"def {new} : Input → Option Nat := {expr}\n")
        chunk = json.dumps("\n".join(reversed(raw[start:start+size])))
        body.append(f"""trace_clauses rev{i} {chunk}
noncomputable def blocks{i+1} : BlocksCNF := rev{i} :: blocks{i}
""")
        checks.append(f"""trace_refl checked{i} :
  advance program {i} ⟨{prev},{old},blocks{i}.flatten⟩ = ⟨{after},{new},rev{i} ++ blocks{i}.flatten⟩
""")
        joins.append(f"""theorem snap{i+1} : Snapshot program {i+1} {after} {new} blocks{i+1} :=
  @next_closed program {i} {prev} {after} {old} {new} blocks{i} rev{i}
    snap{i} (lt_of_lt_of_eq (by decide : {i} < {n}) programLen.symm) checked{i}
""")
        prev, old = after, new
    if len(addresses) != count or prev != variables:
        raise ValueError("trace and input dimensions disagree")
    return "".join(body), addresses, checks, "".join(joins)


def premise_parts(positions, proof, blocks, limit=128):
    """Follow the checker's balanced tree, independently verifying bounded subtrees."""
    parts = []

    def subtree(lo, hi, tree):
        mark = f"p{lo}_{hi}"
        if hi - lo <= limit:
            parts.append(f"""def {mark}Ids : List (Nat × Nat) := {positions[lo:hi]}
trace_refl {mark}Ok :
  checkBlocks {blocks} {mark}Ids ({tree}).support.cnf = true
theorem {mark} : Occurs {blocks} ({tree}) :=
  @occurs_part {blocks} {mark}Ids ({tree}) {mark}Ok
""")
            return mark
        mid = (lo + hi) // 2
        left = subtree(lo, mid, f"premiseHalf true ({tree})")
        right = subtree(mid, hi, f"premiseHalf false ({tree})")
        return f"(@occurs_node {blocks} ({tree}) {left} {right})"

    node = subtree(0, len(positions), f"{proof}.cnf")
    return parts, f"theorem occurrences : Occurs {blocks} {proof}.cnf :=\n  {node}\n"


def modules(index, steps, raw, ids, replay, proof, empty, chunk, share=None):
    if not all(re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_]*", s) for s in (replay, proof)):
        raise ValueError("bad module or theorem name")
    body, addresses, checks, joins = declarations(index, steps, raw, share)
    if not all(1 <= k <= len(addresses) for k in ids) or not ids:
        raise ValueError("bad premise list")
    n = len(steps)
    stem = f"Order17Link{index}"
    ns = f"Trace{index}"
    header = f"""
open CaseCNF CaseCNF.RawCircuit DegreeFiveOClique.Census DegreeFiveOClique.Order17Replay
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace {ns}
"""
    footer = f"end {ns}\n"
    data = f"{stem}Data"
    shared = f"import Order17Link{share[0]}\n" if share else ""
    yield data, shared + "import Order17TreeSupport\n" + header + body + footer
    imports = []
    for i in range(0, len(checks), chunk):
        name = f"{stem}Steps{i+n-len(checks)}"
        yield name, f"import {data}\n" + header + "".join(checks[i:i+chunk]) + footer
        imports.append(f"import {name}\n")
    parts, root = premise_parts([addresses[k-1] for k in ids], proof, f"blocks{n}")
    first = re.sub(r"_Block[0-9]+$", "_Block0", replay)
    for i in range(0, len(parts), 32):
        name = f"{stem}Premises{i}"
        yield name, f"import {data}\nimport {first}\n" + header + "".join(parts[i:i+32]) + footer
        imports.append(f"import {name}\n")
    yield stem, f"import {replay}\n" + "".join(imports) + header + root + joins + f"""
theorem refuted : Refuted {index} :=
  snapshot_tree_unsat (xs := program) snap{n} programLen
    (rup_step% {proof} {empty}) occurrences
#print axioms refuted
""" + footer


def check(index, raw, ids, replay, proof, empty, dest, chunk=64, share=None, replay_task=None):
    if chunk <= 0 or not 0 <= index < 299:
        raise ValueError("invalid chunk size or index")
    dest = dest.resolve()
    dest.mkdir(exist_ok=True, parents=True)
    trace = subprocess.check_output(["lean", "-j", "1", "--run", "order17/profile/ExportTrace.lean",
                                     str(index)], cwd=ROOT)
    paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(dest), *paths]))
    files = modules(index, trace.decode().splitlines(), raw.read_text().splitlines(),
                    ids, replay, proof, empty, chunk, share)
    # Every transition block imports only the checked data module. Compile
    # independent blocks in parallel, then join only after every check passes.
    workers = int(os.environ.get("ORDER17_WORKERS", "1"))
    if not 1 <= workers <= 4:
        raise ValueError("invalid Lean process limits")

    def build(item):
        name, text = item
        src = dest / f"{name}.lean"
        src.write_bytes(text.encode())
        print(hashlib.sha256(src.read_bytes()).hexdigest(), name, flush=True)
        run = subprocess.run(["lean", "-j", "1", "-o", f"{name}.olean", src.name],
                             cwd=dest, env=env, stdout=subprocess.PIPE, text=True)
        print(run.stdout, end="", flush=True)
        run.check_returncode()
        return run

    data, *parts, final = files
    with ThreadPoolExecutor(max_workers=workers) as pool, ThreadPoolExecutor(max_workers=1) as rup:
        pending = rup.submit(replay_task) if replay_task else None
        build(data)
        list(pool.map(build, [part for part in parts if "Steps" in part[0]]))
        if pending:
            pending.result()
        list(pool.map(build, [part for part in parts if "Premises" in part[0]]))
    run = build(final)
    expect = f"'Trace{index}.refuted' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if expect not in run.stdout.splitlines():
        raise ValueError(f"missing or unexpected audit for {final[0]}")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("index", type=int)
    ap.add_argument("raw", type=Path)
    ap.add_argument("ids", type=Path, help="input-ids.json from the raw replay")
    ap.add_argument("replay", help="last compiled RUP block module in destination")
    ap.add_argument("proof", help="factored RUP theorem name")
    ap.add_argument("empty", type=int, help="empty-clause LRAT id")
    ap.add_argument("dest", type=Path)
    ap.add_argument("--chunk", type=int, default=64)
    ap.add_argument("--share", type=int, nargs=2, metavar=("INDEX", "STEPS"),
                    help="import a checked prefix from another linked module")
    args = ap.parse_args()
    check(args.index, args.raw, json.loads(args.ids.read_text()), args.replay, args.proof,
          args.empty, args.dest, args.chunk, args.share)
