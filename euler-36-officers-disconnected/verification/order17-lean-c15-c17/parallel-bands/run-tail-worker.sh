#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 3 ]]; then
  printf 'Usage: %s LEAN_BIN SERIAL_BUILD PARALLEL_BUILD\n' "$0" >&2
  exit 2
fi
source_dir=$(cd -- "$(dirname -- "$0")" && pwd)
lean=$(realpath "$1")
serial=$(realpath "$2")
work=$(realpath "$3")
exec 9>"$work/local-tail.lock"
flock -n 9
export C17_JOBS=1
cd -- "$work"

plan=$(python3 - <<'PY'
import json
with open('manifest.json') as stream:
    plan = json.load(stream)
print('\n'.join(unit['module'] for unit in reversed(plan['units'])))
PY
)
for module in $plan; do
  if [[ $module == LocalC17KernelBand* ]]; then
    serial_module=${module#Local}
    if python3 - "$serial/commands.jsonl" "$serial_module" <<'PY'
import json
import sys

def succeeded(line):
    try:
        record = json.loads(line)
    except json.JSONDecodeError:
        return False
    return record['module'] == sys.argv[2] and record['exit'] == 0

with open(sys.argv[1]) as stream:
    sys.exit(0 if any(succeeded(line) for line in stream) else 1)
PY
    then
      printf 'Serial replay already covers %s.\n' "$module"
      break
    fi
  fi
  if [[ -f $module.olean.sha256 ]] && sha256sum --status -c "$module.olean.sha256"; then
    printf 'Reused checked %s.\n' "$module"
    continue
  fi
  printf 'Building %s at %s.\n' "$module" "$(date -u +%FT%TZ)"
  bash "$source_dir/build-profile.sh" "$lean" "$serial" "$work" local "$module"
  sha256sum "$module.olean" | tee "$module.olean.sha256"
done
