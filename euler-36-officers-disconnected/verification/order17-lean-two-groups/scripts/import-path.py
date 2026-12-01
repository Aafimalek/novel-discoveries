#!/usr/bin/env python3
"""import-path.py MODULE.lean ROOT ... [--src DIR ...] -- LEAN_PATH for MODULE's import closure.

Roots are searched in order (recursively); the first copy of DIR/<A/B>.olean wins, as with an
ordered LEAN_PATH. Other copies with a different SHA-256 are reported (NOTE). Imports are read
from the .lean next to the object, else from a --src directory; modules without any source are
reported (NO-SOURCE) and their imports are not followed. Output: one line per needed module
(name, olean SHA-256, path), then the LEAN_PATH (directories in order of first need).
Exit 1 if a module is missing.
"""
import hashlib, os, re, sys
from pathlib import Path

EXTERNAL = ("Mathlib", "Std", "Lean", "Init", "Batteries", "Aesop", "Qq", "ProofWidgets", "Plausible",
            "ImportGraph", "LeanSearchClient", "Lake")
args = sys.argv[1:]
srcdirs = [Path(a) for a in args[args.index("--src") + 1:]] if "--src" in args else []
args = args[:args.index("--src")] if "--src" in args else args
top, roots = Path(args[0]), args[1:]
index = {}
for r in roots:
    for d, _, fs in sorted(os.walk(r)):
        for f in sorted(fs):
            if f.endswith(".olean"):
                p = Path(d) / f
                if p not in index.setdefault(f[:-6], []):
                    index[f[:-6]].append(p)

def imports(text):
    return re.findall(r"^import\s+(\S+)", text, re.M)

import functools
@functools.lru_cache(maxsize=None)
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

need, order, todo, missing = {}, [], imports(top.read_text()), False
while todo:
    m = todo.pop()
    if m in need or m.split(".")[0] in EXTERNAL:
        continue
    rel = m.replace(".", "/") + ".olean"
    copies = [c for c in index.get(rel.split("/")[-1][:-6], []) if str(c).endswith("/" + rel)]
    if not copies:
        print("MISSING", m); missing = True; need[m] = None; continue
    p = copies[0]; h = sha(p)
    for c in copies[1:]:
        if sha(c) != h:
            print("NOTE differing copy", m, c)
    need[m] = (p, h)
    root = str(p)[: -len(rel) - 1]
    if root not in order:
        order.append(root)
    cands = [p.with_suffix(".lean")] + [s / (m.replace(".", "/") + ".lean") for s in srcdirs]
    s = next((c for c in cands if c.exists()), None)
    if s:
        todo.extend(imports(s.read_text()))
    else:
        print("NO-SOURCE", m)

def resolve(path, m):
    """Lean's SearchPath.findWithExt: the first entry holding the root package dir or file."""
    root = m.split(".")[0]
    for d in path:
        if os.path.isdir(os.path.join(d, root)) or os.path.exists(os.path.join(d, root + ".olean")):
            return Path(d) / (m.replace(".", "/") + ".olean")
    return None

# Reorder until every needed module resolves, Lean's way, to the selected object.
for _ in range(10 * len(order) + 10):
    bad = None
    for m, v in need.items():
        if v and resolve(order, m) != v[0]:
            bad = (m, v); break
    if not bad:
        break
    m, (p, h) = bad
    want = str(p)[: -len(m.replace(".", "/") + ".olean") - 1]
    got = resolve(order, m)
    got_dir = str(got)[: -len(m.replace(".", "/") + ".olean") - 1] if got else None
    if got and got.exists() and sha(got) == h:
        need[m] = (got, h); continue          # an identical copy earlier on the path: fine
    order.remove(want)
    order.insert(order.index(got_dir) if got_dir in order else 0, want)
else:
    print("UNRESOLVABLE path order"); missing = True
for m, v in need.items():
    if v and (resolve(order, m) is None or not resolve(order, m).exists() or sha(resolve(order, m)) != v[1]):
        print("RESOLVE-MISMATCH", m); missing = True
for m, v in sorted(need.items()):
    if v:
        print(m, v[1], v[0])
print("modules", len(need), "dirs", len(order))
print(":".join(order))
sys.exit(1 if missing else 0)
