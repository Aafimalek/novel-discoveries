#!/usr/bin/env python3
"""Dependency-ordered parallel strict replay of the staged 149 closure.

Each module is checked exactly as `replay-clean.sh` checks it: one Lean
process with `-j1`, warnings as errors, output to `<module>.olean.partial.olean`,
renamed to `<module>.olean` with a `replay-logs/<module>.lean.ok` marker only
after Lean exits 0, and the full Lean output in `replay-logs/<module>.lean.log`.
A module starts only after every project module it imports has its marker.

At the user's request (2026-12-01) the memory cap and the timeout are
relaxed: modules start at `BASE_M`, a module that hits Lean's memory limit is
retried once at `HIGH_M`, and a module that times out is retried once with
`LONG_TIMEOUT_SEC`.  The sum of the running processes' `-M` stays within
`BUDGET_MB`, and a process starts only when WSL MemAvailable exceeds its
`-M` plus 1 GiB.  A failure whose peak RSS reached 90% of the cap counts as a
memory failure, because Lean can report it as a stuck kernel reduction.
`parallel-ledger.tsv` records the `-M`, timeout, time,
peak RSS and SHA-256 of every module checked here.

usage: MATHLIB_LEAN_PATH=... replay-parallel.py STAGE LEAN_BIN
"""
import hashlib
import os
import re
import subprocess
import sys
import time
from pathlib import Path

AUDIT = 'AuditLowMemoryRealAssembly147.lean'
FINAL = 'NineSeparatedSubsetSums.separated_nine_at_least_149'
IMPORT = re.compile(r'(?m)^(?:(?:public|private|meta) )?import (NineSeparatedSubsetSums[.][A-Za-z0-9_.]+)[ \t]*$')
JOBS = int(os.environ.get('JOBS', '4'))
BUDGET_MB = int(os.environ.get('BUDGET_MB', '10000'))
BASE_M = int(os.environ.get('BASE_M', '2450'))
HIGH_M = int(os.environ.get('HIGH_M', '6000'))
TIMEOUT = int(os.environ.get('TIMEOUT_SEC', '3600'))
LONG_TIMEOUT = int(os.environ.get('LONG_TIMEOUT_SEC', '14400'))


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def mem_available_kib():
    for line in Path('/proc/meminfo').read_text().splitlines():
        if line.startswith('MemAvailable:'):
            return int(line.split()[1])
    raise SystemExit('Cannot read MemAvailable')


def log(msg):
    print(time.strftime('%H:%M:%S ') + msg, flush=True)


def main(stage, lean):
    os.chdir(stage)
    subprocess.run(['sha256sum', '--strict', '--quiet', '-c', 'SHA256SUMS'], check=True)
    order_text = Path('BUILD_ORDER.txt').read_text()
    closure = subprocess.check_output([sys.executable, 'source-closure.py', AUDIT]).decode()
    if closure != order_text:
        raise SystemExit('BUILD_ORDER.txt differs from the source closure')
    order = order_text.splitlines()
    index = {src: i + 1 for i, src in enumerate(order)}
    deps = {src: [m.split('.', 1)[0] + '/' + m.split('.', 1)[1].replace('.', '/') + '.lean'
                  for m in IMPORT.findall(Path(src).read_text())] for src in order}
    env = dict(os.environ, LEAN_PATH=f'{stage}:{os.environ["MATHLIB_LEAN_PATH"]}')
    Path('replay-logs').mkdir(exist_ok=True)
    ledger = stage.parent / 'parallel-ledger.tsv'
    if not ledger.exists():
        ledger.write_text('index\tmodule\tM_MiB\ttimeout_s\telapsed_s\tpeak_rss_kib\tsource_sha256\tobject_sha256\n')

    def on_disk(src):
        obj = src[:-5] + '.olean'
        return Path(obj).is_file() and Path(obj).stat().st_size > 0 and Path(f'replay-logs/{Path(src).name}.ok').is_file()

    verified = {src for src in order if src != AUDIT and on_disk(src)}
    done = verified.__contains__
    log(f'{len(verified)} modules already carry a receipt; JOBS={JOBS} BUDGET_MB={BUDGET_MB} '
        f'BASE_M={BASE_M} HIGH_M={HIGH_M} TIMEOUT_SEC={TIMEOUT} LONG_TIMEOUT_SEC={LONG_TIMEOUT}')

    sources = [s for s in order if s != AUDIT]
    attempts = {}            # src -> (M, timeout) for the next attempt
    running = {}             # src -> (proc, M, timeout, timefile, t0)
    failed = {}
    while True:
        finished = [s for s, r in running.items() if r[0].poll() is not None]
        for src in finished:
            proc, m, tmo, timefile, t0 = running.pop(src)
            name = Path(src).name
            obj = src[:-5] + '.olean'
            partial = obj + '.partial.olean'
            metrics = Path(timefile).read_text().strip().splitlines()[-1] if Path(timefile).exists() else ''
            Path(timefile).unlink(missing_ok=True)
            text = Path(f'replay-logs/{name}.log').read_text(errors='replace')
            if proc.returncode == 0:
                os.replace(partial, obj)
                Path(f'replay-logs/{name}.ok').touch()
                verified.add(src)
                el = re.search(r'elapsed_s=(\S+)', metrics)
                rss = re.search(r'peak_rss_kib=(\S+)', metrics)
                with ledger.open('a') as f:
                    f.write(f'{index[src]}\t{src}\t{m}\t{tmo}\t{el and el[1]}\t{rss and rss[1]}\t{sha(src)}\t{sha(obj)}\n')
                log(f'ok   [{index[src]}/{len(order)}] {src} M={m} timeout={tmo} {metrics}')
                continue
            Path(partial).unlink(missing_ok=True)
            peak = re.search(r'peak_rss_kib=(\d+)', metrics)
            # Near the cap, Lean can also report a stuck kernel reduction.
            near_cap = peak is not None and int(peak[1]) >= 0.9 * m * 1024
            if ('memory_exception' in text or near_cap) and m < HIGH_M:
                attempts[src] = (HIGH_M, tmo)
                log(f'mem  [{index[src]}] {src} failed near -M{m} ({metrics}); retrying at -M{HIGH_M}')
            elif proc.returncode in (124, 137) and tmo < LONG_TIMEOUT:
                attempts[src] = (m, LONG_TIMEOUT)
                log(f'time [{index[src]}] {src} hit {tmo}s ({metrics}); retrying with {LONG_TIMEOUT}s')
            else:
                failed[src] = proc.returncode
                log(f'FAIL [{index[src]}] {src} M={m} timeout={tmo} exit={proc.returncode} {metrics}')
                print(text[-3000:], flush=True)
        retry = stage.parent / 'retry-failed'
        if retry.exists():
            # A staged repair changed failed sources: verify the manifest and retry them.
            subprocess.run(['sha256sum', '--strict', '--quiet', '-c', 'SHA256SUMS'], check=True)
            retry.unlink()
            log(f'retrying {len(failed)} failed modules after a staged repair')
            for src in failed:
                attempts.pop(src, None)
            failed.clear()
        blocked = set(failed)
        reserved = sum(r[1] for r in running.values())
        for src in sources:
            if len(running) >= JOBS:
                break
            if src in running or src in failed or done(src):
                continue
            if any(d in blocked or not done(d) for d in deps[src]):
                continue
            m, tmo = attempts.get(src, (BASE_M, TIMEOUT))
            if reserved + m > BUDGET_MB or mem_available_kib() < (m + 1024) * 1024:
                break  # keep dependency order; wait for memory
            name = Path(src).name
            obj = src[:-5] + '.olean'
            partial = obj + '.partial.olean'
            Path(partial).unlink(missing_ok=True)
            Path(f'replay-logs/{name}.ok').unlink(missing_ok=True)
            timefile = f'replay-logs/{name}.time'
            cmd = ['/usr/bin/time', '-f', 'elapsed_s=%e peak_rss_kib=%M exit=%x', '-o', timefile,
                   'timeout', '--kill-after=10', str(tmo), 'nice', '-n', '10', lean,
                   '-DwarningAsError=true', '-j1', f'-M{m}', '-R', str(stage), '-o', partial, src]
            with open(f'replay-logs/{name}.log', 'wb') as out:
                proc = subprocess.Popen(cmd, stdout=out, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, env=env)
            running[src] = (proc, m, tmo, timefile, time.time())
            reserved += m
            log(f'start [{index[src]}/{len(order)}] {src} M={m} timeout={tmo}')
        if not running:
            break
        time.sleep(0.5)

    pending = [s for s in sources if not done(s)]
    if failed or pending:
        log(f'Stopped: {len(failed)} failed, {len(pending)} unverified of {len(sources)} modules.')
        for src, rc in failed.items():
            log(f'failed [{index[src]}] {src} exit={rc}')
        return 1
    log(f'All {len(sources)} modules verified. Running {AUDIT}.')
    m = BASE_M
    while True:
        with open('replay-logs/final-audit.log', 'wb') as out:
            rc = subprocess.run(['timeout', '--kill-after=10', str(LONG_TIMEOUT), 'nice', '-n', '10', lean,
                                 '-DwarningAsError=true', '-j1', f'-M{m}', AUDIT],
                                stdout=out, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, env=env).returncode
        text = Path('replay-logs/final-audit.log').read_text()
        if rc != 0 and 'memory_exception' in text and m < HIGH_M:
            m = HIGH_M
            continue
        break
    print(text, flush=True)
    match = re.search(r"^'" + re.escape(FINAL) + r"' depends on axioms: \[([^\]]*)\]$", text, re.M)
    if rc != 0 or match is None or set(map(str.strip, match[1].split(','))) != {'propext', 'Classical.choice', 'Quot.sound'}:
        log(f'Final audit failed (exit {rc}, -M{m}).')
        return 1
    log(f'{FINAL}: final axiom audit passed at -M{m}.')
    return 0


if __name__ == '__main__':
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    sys.exit(main(Path(sys.argv[1]).resolve(), str(Path(sys.argv[2]).resolve())))
