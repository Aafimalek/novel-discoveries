#!/usr/bin/env python3
"""cubesolve.py CORE.cnf CUBES.icnf OUTDIR : solve CORE+cube with cadical --lrat, trim, log hints."""
import subprocess, sys, time
from pathlib import Path
core, cubes, out = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]); out.mkdir(exist_ok=True)
CAD = "/var/tmp/claude-tools/cadical/build/cadical"; TRIM = "/var/tmp/claude-tools/lrat-trim/lrat-trim"
lines = core.read_text().splitlines(); hdr = lines[0].split(); body = lines[1:]
log = open(out / "cubes.log", "a")
for i, l in enumerate(cubes.read_text().splitlines()):
    lits = [int(x) for x in l.split()[1:-1]]
    n = f"c{i:03d}"; cnf = out / f"{n}.cnf"
    cnf.write_text(f"p cnf {hdr[2]} {len(body) + len(lits)}\n" + "\n".join(body) + "\n" + "".join(f"{x} 0\n" for x in lits))
    t = time.time()
    r = subprocess.run(["nice", "-n", "10", CAD, "-q", "--lrat", "--no-binary", str(cnf), str(out / f"{n}.lrat")], capture_output=True, text=True)
    dt = time.time() - t
    tr = subprocess.run(["nice", "-n", "10", TRIM, "-a", str(cnf), str(out / f"{n}.lrat"), str(out / f"{n}.trim.lrat")], capture_output=True, text=True)
    h = a = 0
    for ln in open(out / f"{n}.trim.lrat"):
        f = ln.split()
        if f[1] == "d": continue
        z = f.index("0", 1); a += 1; h += len(f) - z - 2
    ok = "s VERIFIED" in tr.stdout + tr.stderr
    log.write(f"{n} rc={r.returncode} t={dt:.1f} adds={a} hints={h} verified={ok} cube={lits}\n"); log.flush()
    (out / f"{n}.lrat").unlink(); (out / f"{n}.trim.lrat").unlink(); cnf.unlink()
