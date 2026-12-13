"""Recompile all project modules in an empty directory using only cached dependencies."""

import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[2]


def build(output):
    output = output.resolve()
    output.mkdir(exist_ok=False, parents=True)
    packages = (ROOT / ".lake/packages").resolve()
    paths = [str(p / ".lake/build/lib/lean") for p in packages.iterdir() if p.is_dir()]
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join([str(output), *paths]))
    version = subprocess.check_output(["lean", "--version"], env=env, text=True)
    print(version, flush=True)
    if "version 4.19.0," not in version:
        raise RuntimeError("expected Lean 4.19.0")
    hashes = {name: sha for sha, name in (line.split("  ", 1) for line in
              (ROOT / "order17/leanpass/SHA256SUMS").read_text().splitlines())}
    config = tomllib.loads((ROOT / "lakefile.toml").read_text())
    sources = {n: ROOT / lib.get("srcDir", ".") / (n + ".lean")
               for lib in config["lean_lib"] for n in lib["roots"]}
    checked = set()

    def visit(name):
        if name in checked:
            return
        src = sources[name]
        text = src.read_text(encoding="utf-8")
        for other in re.findall(r"^import\s+(\w+)", text, flags=re.MULTILINE):
            if other in sources:
                visit(other)
        rel = src.relative_to(ROOT).as_posix()
        digest = hashlib.sha256(text.encode()).hexdigest()
        if digest != hashes[rel]:
            raise ValueError(f"source hash mismatch for {rel}")
        print(f"{len(checked)+1}/{len(sources)} {digest} {rel}", flush=True)
        run = subprocess.run(["lean", "-j", "1", "-o", str(output / (name + ".olean")), src.name],
                             cwd=src.parent, env=env, text=True, encoding="utf-8",
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(run.stdout, end="", flush=True)
        run.check_returncode()
        if "declaration uses 'sorry'" in run.stdout:
            raise ValueError(f"placeholder in {name}")
        for line in run.stdout.splitlines():
            if "depends on axioms:" in line:
                axioms = line.split("depends on axioms: ", 1)[1].strip("[]").split(", ")
                if set(axioms) - {"propext", "Classical.choice", "Quot.sound"}:
                    raise ValueError(line)
        checked.add(name)

    for name in sources:
        visit(name)
    print(f"Rebuilt {len(checked)} source modules", flush=True)


if __name__ == "__main__":
    build(Path(sys.argv[1]))
