#!/usr/bin/env bash
set -euo pipefail

if [[ $# -lt 4 || ! $4 =~ ^(local|link)$ ]]; then
  printf 'Usage: %s LEAN_BIN CORE_OLEAN_DIR STAGE_DIR {local|link} [MODULE ...]\n' "$0" >&2
  exit 2
fi
lean=$(realpath "$1")
core=$(realpath "$2")
work=$(realpath "$3")
phase=$4
shift 4
jobs=${C17_JOBS:-1}
if [[ ! $jobs =~ ^[12]$ || ( $phase == link && $jobs != 1 ) ]]; then
  printf 'Use C17_JOBS=1 or 2 for local modules and 1 for links.\n' >&2
  exit 2
fi

cd -- "$work"
export LEAN_PATH="$work:$core:${LEAN_PATH:-}"
export lean work
version=$("$lean" --version)
plan=$(python3 - "$phase" "$core" "$version" "$@" <<'PY'
from hashlib import file_digest
from pathlib import Path
import json
import sys

manifest = json.loads(Path('manifest.json').read_bytes())
if sys.argv[3] != manifest['lean']:
    raise SystemExit('The staged profile expects the pinned Linux Lean version')
with (Path(sys.argv[2]) / 'core.cnf').open('rb') as stream:
    if file_digest(stream, 'sha256').hexdigest() != manifest['core']:
        raise SystemExit('The exact-core cache input hash did not match')
if sys.argv[1] == 'link':
    core = Path(sys.argv[2])
    join = manifest['join_import']
    receipts = [json.loads(line) for line in (core / 'commands.jsonl').read_text().splitlines()]
    matching = [record for record in receipts if record['module'] == join]
    if not matching or matching[-1]['exit'] != 0 or not (core / f'{join}.olean').is_file():
        raise SystemExit('Build the selected serial join module before linking')
    with (core / f'{join}.olean').open('rb') as stream:
        if file_digest(stream, 'sha256').hexdigest() != matching[-1]['olean_sha256']:
            raise SystemExit('The serial join object differs from its build receipt')
for name, expected in manifest['sources'].items():
    with Path(name).open('rb') as stream:
        assert file_digest(stream, 'sha256').hexdigest() == expected, name
key = 'module' if sys.argv[1] == 'local' else 'link'
ordered = [unit[key] for unit in manifest['units']]
wanted = set(sys.argv[4:]) or set(ordered)
if wanted - set(ordered):
    raise SystemExit(f'Unknown modules: {wanted - set(ordered)}')
print('\n'.join(module for module in ordered if module in wanted))
PY
)

run_module() {
  local module="$1"
  /usr/bin/time -f 'elapsed_s=%e peak_rss_kib=%M exit=%x' timeout 240 nice -n 15 "$lean" \
    -j1 -M2450 -DwarningAsError=true -R "$work" \
    -o "$work/$module.olean" "$work/$module.lean" > "$module.log" 2>&1
}
export -f run_module

status=0
if [[ $phase == local ]]; then
  printf '%s\n' "$plan" | xargs -n1 -P "$jobs" bash -c 'run_module "$1"' worker || status=$?
else
  run_module ParallelBandBridge
  while IFS= read -r module; do
    if run_module "$module"; then
      continue
    else
      status=$?
      break
    fi
  done <<< "$plan"
fi

while IFS= read -r module; do
  if [[ -f "$module.log" ]]; then cat "$module.log"; fi
done <<< "$plan"
exit "$status"
