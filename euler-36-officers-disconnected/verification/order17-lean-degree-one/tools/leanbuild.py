#!/usr/bin/env python3
"""leanbuild.py DIR RECEIPTS MOD... : build each module DIR/MOD.lean in order (skip if .olean exists)
with -j1 -M2450 -DwarningAsError=true; append a JSON receipt per module."""
import hashlib, json, subprocess, sys, time, os
from pathlib import Path
LEAN = "/var/tmp/codex-euler-lean-v436/verified/lean-4.36.0-linux/bin/lean"
d = Path(sys.argv[1]); rec = open(sys.argv[2], "a")
mem = os.environ.get("LEANMEM", "2450")
lp = str(d) + ":" + Path("/var/tmp/codex-euler-lean-v436/native-lean-path").read_text().strip()
extra = os.environ.get("EXTRA_LEAN_PATH")
if extra: lp = extra + ":" + lp
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
for mod in sys.argv[3:]:
    src = d / (mod.replace(".", "/") + ".lean"); obj = src.with_suffix(".olean")
    if obj.exists(): print(mod, "exists", flush=True); continue
    if src.stat().st_size == 0: sys.exit(f"empty source {src}")
    t = time.time()
    r = subprocess.run(["nice", "-n", "10", "/usr/bin/time", "-f", "%M", LEAN, "-j1", f"-M{mem}", "-DwarningAsError=true",
                        "-R", str(d), "-o", str(obj), str(src)], capture_output=True, text=True,
                       env={"LEAN_PATH": lp, "PATH": "/usr/bin:/bin"})
    out = r.stdout + r.stderr; src.with_suffix(".out").write_text(out)
    last = out.strip().splitlines()[-1] if out.strip() else ""
    R = {"module": mod, "exit": r.returncode, "seconds": round(time.time() - t, 2),
         "peak_rss_kib": int(last) if last.isdigit() else None, "source_sha256": sha(src),
         "olean_sha256": sha(obj) if r.returncode == 0 and obj.exists() else None,
         "axioms": [l for l in out.splitlines() if "axioms" in l]}
    rec.write(json.dumps(R) + "\n"); rec.flush()
    print(json.dumps(R), flush=True)
    if r.returncode: print(out[-4000:], flush=True); sys.exit(1)
