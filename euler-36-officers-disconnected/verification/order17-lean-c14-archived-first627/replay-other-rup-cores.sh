#!/usr/bin/env bash
set -euo pipefail
: "${1:?Supply the output of replay-original-cases.sh}"
: "${2:?Supply a new output directory}"
: "${3:?Supply Kissat 4.0.4}"
: "${4:?Supply pinned DRAT-trim}"
: "${5:?Supply pinned lrat-check}"
mkdir "$2"
cases=$(cd "$1" && pwd)
out=$(cd "$2" && pwd)
for n in 15 16 17; do
    input="$cases/c$n.core.cnf"
    dest="$out/c$n"
    python3 - "$cases/c$n.cnf" "$input" <<'PY'
from pathlib import Path
import sys

def read(path):
    source = Path(path).read_bytes().splitlines()
    header, *rows = [line for line in source if line and not line.startswith(b"c ")]
    assert header.split()[:2] == [b"p", b"cnf"]
    assert len(rows) == int(header.split()[3])
    return int(header.split()[2]), [tuple(map(int, row.split())) for row in rows]

original_vars, original = read(sys.argv[1])
core_vars, core = read(sys.argv[2])
assert original_vars == core_vars
original_ordered = set(original)
original_signed = {tuple(sorted(row)) for row in original}
assert all(tuple(sorted(row)) in original_signed for row in core)
ordered = sum(row in original_ordered for row in core)
print(f"checked exact signed membership of {len(core)} rows ({ordered} with unchanged literal order)")
PY
    status=0
    timeout 30 nice -n 10 "$3" --plain "$input" "$dest.drat" >"$dest.solve.log" 2>&1 || status=$?
    test "$status" = 20
    timeout 60 "$4" "$input" "$dest.drat" -U -L "$dest.lrat" >"$dest.check.log" 2>&1
    tr -d '\r' <"$dest.check.log" | grep -E 'lemmas in core|^s VERIFIED$'
    timeout 90 "$5" "$input" "$dest.lrat" >"$dest.lrat-check.log"
    grep -x 'c VERIFIED' "$dest.lrat-check.log"
    sha256sum "$input" "$dest.drat" "$dest.lrat"
done
