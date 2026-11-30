#!/usr/bin/env python3
"""Rebuild the thirteen earlier all-used cases on the flattened C14GeometryDeps base.

Usage: build_unified.py VERIFICATION_DIR UNIFIED_DIR LEAN MATHLIB_PATH [case ...]
UNIFIED_DIR/base must hold C14GeometryDeps00-06 (.lean/.olean). Shims named
EulerAllUsedFullGeometry, EulerAllUsedConditionalRefutations and
ArchiveCoreBlocks re-export C14GeometryDeps06, whose flattened content
already contains those modules. Each case archive is extracted to
UNIFIED_DIR/cases/<case>; fixtures go to one shared UNIFIED_DIR/fixtures tree.
Modules reachable from <Case>Linked and <Case>ImportAudit are built in import
order with -j1 -M2450 -DwarningAsError=true. Receipts go to receipts.jsonl.
"""
import hashlib, json, re, shutil, subprocess, sys, tarfile, time
from pathlib import Path

CASES = ["c01", "c02", "c03", "c04", "c05", "c06", "c07", "c08", "c09", "c11", "c12", "c13", "pilot"]
PILOT_SHIM = """import EulerBatch.FactoredDriver

factored_rup allused_core_unsat_factored
  (include_str \"core.cnf\") (include_str \"core.lrat\")

#print axioms allused_core_unsat_factored
"""
SHIMS = ["EulerAllUsedFullGeometry", "EulerAllUsedConditionalRefutations", "ArchiveCoreBlocks"]

def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def main():
    ver, uni, lean, mlpath = map(Path, sys.argv[1:5]); want = sys.argv[5:] or CASES
    base, fx = uni / "base", uni / "fixtures"; fx.mkdir(parents=True, exist_ok=True)
    for s in SHIMS:
        (base / f"{s}.lean").write_text("import C14GeometryDeps06\n")
    receipts = (uni / "receipts.jsonl").open("a")
    def build(mod, root, lean_path):
        src = root / (mod.replace(".", "/") + ".lean"); obj = src.with_suffix(".olean")
        if obj.exists(): return 0
        t = time.time()
        r = subprocess.run(["/usr/bin/time", "-f", "%M", "timeout", "14400", str(lean), "-j1", "-M2450",
                            "-DwarningAsError=true", "-R", str(root), "-o", str(obj), str(src)],
                           capture_output=True, text=True, env={"LEAN_PATH": lean_path, "PATH": "/usr/bin:/bin"})
        out = r.stdout + r.stderr; (src.with_suffix(".out")).write_text(out)
        rec = {"module": mod, "exit": r.returncode, "seconds": round(time.time() - t, 2),
               "peak_rss_kib": int(out.strip().splitlines()[-1]) if out.strip().splitlines()[-1].isdigit() else None,
               "source_sha256": sha(src), "olean_sha256": sha(obj) if r.returncode == 0 else None,
               "axioms": [l for l in out.splitlines() if "depends on axioms" in l or "does not depend" in l]}
        receipts.write(json.dumps(rec) + "\n"); receipts.flush()
        print(mod, rec["exit"], rec["seconds"], *rec["axioms"], sep=" | ", flush=True)
        if r.returncode: print(out[-3000:], flush=True)
        return r.returncode
    lp_base = f"{base}:{mlpath}"
    for s in SHIMS:
        if build(s, base, lp_base): return 1
    for case in want:
        cdir = uni / "cases" / case
        if not cdir.exists():
            cdir.mkdir(parents=True)
            with tarfile.open(ver / f"order17-lean-{case}-geometry-link" / f"euler-{case}-geometry-replay.tar.gz") as t:
                t.extractall(cdir, filter="data")
            (cdir / "ArchiveCoreBlocks.lean").unlink(missing_ok=True)
            for f in (cdir / "fixtures").rglob("*"):
                rel = f.relative_to(cdir / "fixtures"); dst = fx / rel
                if f.is_dir(): dst.mkdir(parents=True, exist_ok=True); continue
                if dst.exists() and f.suffix == ".lean" and sha(dst) != sha(f):
                    raise SystemExit(f"conflicting fixture {rel}")
                if not dst.exists(): dst.parent.mkdir(parents=True, exist_ok=True); shutil.copyfile(f, dst)
        extra = [fx / "Pilot"] if (fx / "Pilot").is_dir() else []
        if case == "pilot":
            # Pilot's archived FactoredCore.lean inlines a copy of the factored_rup driver,
            # which clashes with EulerBatch.FactoredDriver in a joint environment. The two
            # driver bodies differ only in prefixing the current namespace, which is empty
            # here, so this thin module yields byte-identical declaration names and terms.
            (fx / "Pilot" / "FactoredCore.lean").write_text(PILOT_SHIM)
        lp = ":".join(map(str, [fx, *extra, cdir])) + ":" + lp_base
        def file_of(mod):
            for root in (cdir, fx, *extra):
                p = root / (mod.replace(".", "/") + ".lean")
                if p.exists(): return root, p
            return None, None
        order, seen = [], set()
        def visit(mod):
            if mod in seen: return
            seen.add(mod); root, p = file_of(mod)
            if p is None: return  # base / Mathlib / shim
            for imp in re.findall(r"^import\s+(\S+)", p.read_text(), re.M): visit(imp)
            order.append((mod, root))
        stem = "Pilot" if case == "pilot" else case.upper()
        for top in (f"{stem}Linked", f"{stem}ImportAudit", "ImportAudit"):
            visit(top)
        print(f"== {case}: {len(order)} modules", flush=True)
        for mod, root in order:
            if build(mod, root, lp): print(f"FAILED {case} at {mod}", flush=True); return 1
        print(f"== {case} OK", flush=True)
    return 0

if __name__ == "__main__":
    sys.exit(main())
