#!/usr/bin/env bash
set -euo pipefail

if [[ $# -lt 4 ]]; then
  printf 'Usage: %s LEAN_BIN PINNED_LRAT BUILD_DIR {geometry|proof|final} [BANDS_OR_MODULE ...]\n' "$0" >&2
  exit 2
fi
source_dir=$(cd -- "$(dirname -- "$0")" && pwd)
lean=$(realpath "$1")
trace=$(realpath "$2")
stage=$(realpath "$3")
part=$4
shift 4
export LEAN_PATH="$stage:${LEAN_PATH:?set LEAN_PATH to the pinned Linux Lean dependency objects}"
export PYTHONDONTWRITEBYTECODE=1
cd -- "$stage"
exec 9>g510-lean.lock
flock -n 9

check_version() {
  python3 "$source_dir/g510_memory.py"
  "$lean" --version | tee lean-version.log
  python3 - <<'PY'
import json
from pathlib import Path
expected = json.loads(Path('manifest.json').read_bytes())['lean']
if Path('lean-version.log').read_text().strip() != expected:
    raise SystemExit('Lean version differs from the pinned Linux stage')
PY
}

build_module() {
  local module=$1
  shift
  local inputs=("$module.lean")
  for dependency in "$@"; do
    sha256sum --status -c "$dependency.olean.sha256"
    inputs+=("$dependency.olean")
  done
  if [[ -f $module.inputs.sha256 && -f $module.olean.sha256 ]] && \
     sha256sum --status -c "$module.inputs.sha256" "$module.olean.sha256"; then
    printf '%s verified checkpoint\n' "$module"
    return
  fi
  python3 "$source_dir/g510_memory.py"
  local status=0
  printf '%s\n' "timeout 240 nice -n 10 $lean -j1 -M2450 -DwarningAsError=true -R $stage -o $stage/$module.olean $stage/$module.lean" > "$module.log"
  /usr/bin/time -f 'elapsed_s=%e peak_rss_kib=%M exit=%x' timeout 240 nice -n 10 "$lean" \
    -j1 -M2450 -DwarningAsError=true -R "$stage" \
    -o "$stage/$module.olean" "$stage/$module.lean" >> "$module.log" 2>&1 || status=$?
  cat "$module.log"
  if [[ $status != 0 ]]; then return "$status"; fi
  python3 - "$module.log" <<'PY'
from pathlib import Path
import re
import sys

text = Path(sys.argv[1]).read_text()
for result in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', text):
    if set(map(str.strip, result.split(','))) - {'propext', 'Classical.choice', 'Quot.sound'}:
        raise SystemExit('Axiom audit contains a name outside the standard set')
PY
  sha256sum "${inputs[@]}" > "$module.inputs.sha256"
  sha256sum "$module.olean" | tee "$module.olean.sha256"
}

seal_replay_object() {
  python3 - "$1" <<'PY'
from hashlib import file_digest
import json
from pathlib import Path
import sys

module = sys.argv[1]
receipts = [json.loads(row) for row in Path('commands.jsonl').read_text().splitlines()]
matches = [receipt for receipt in receipts if receipt['module'] == module]
if not matches or matches[-1]['exit'] != 0:
    raise SystemExit(f'The kernel replay of {module} must succeed first')
obj = Path(f'{module}.olean')
with obj.open('rb') as stream:
    digest = file_digest(stream, 'sha256').hexdigest()
if digest != matches[-1]['olean_sha256']:
    raise SystemExit(f'{module} differs from its successful build receipt')
Path(f'{module}.olean.sha256').write_text(f'{digest}  {obj.name}\n', encoding='ascii')
PY
}

edge_shards=(G510Edges[0-9][0-9].lean)
edge_shards=("${edge_shards[@]%.lean}")
case "$part" in
  geometry)
    sha256sum --status -c geometry.sha256
    check_version
    modules=("$@")
    if [[ ${#modules[@]} == 0 ]]; then
      modules=(TowerArithmetic ColourCNF G510Points "${edge_shards[@]}" G510Edges G510AuditGeometry
               AlgebraicWitness ExactEdges RadicalTower)
    fi
    for module in "${modules[@]}"; do
      case "$module" in
        TowerArithmetic|AlgebraicWitness|ColourCNF) build_module "$module" ;;
        ExactEdges) build_module "$module" AlgebraicWitness ;;
        RadicalTower) build_module "$module" TowerArithmetic ExactEdges ;;
        G510Points) build_module "$module" TowerArithmetic ;;
        G510Edges[0-9][0-9]) build_module "$module" G510Points ;;
        G510Edges) build_module "$module" "${edge_shards[@]}" ;;
        G510AuditFirstGeometry) build_module "$module" G510Edges00 ;;
        G510AuditGeometry) build_module "$module" G510Edges ;;
        G510Formula)
          seal_replay_object G510ProofCore
          build_module "$module" G510Edges ColourCNF G510ProofCore
          ;;
        *) printf 'Unknown geometry module %s\n' "$module" >&2; exit 2 ;;
      esac
    done
    ;;
  proof)
    if [[ $# != 1 || ! $1 =~ ^(core|[0-9]+)$ ]]; then
      printf 'Specify core or the maximum number of proof bands to check in this run.\n' >&2
      exit 2
    fi
    proof_limit=(--max-bands "$1")
    if [[ $1 == core ]]; then proof_limit=(--core-only); fi
    nice -n 10 python3 "$source_dir/replay_g510.py" 510 "$stage/core.cnf" "$trace" "$stage" \
      --lean "$lean" --hints 45000 --cache-size 1024 --timeout 240 --resume "${proof_limit[@]}"
    ;;
  final)
    sha256sum --status -c geometry.sha256
    check_version
    seal_replay_object G510KernelTerminal
    build_module G510Final G510Formula RadicalTower G510KernelTerminal
    python3 - <<'PY'
from pathlib import Path
text = Path('G510Final.log').read_text()
for theorem in ('core_eq', 'no_four_colouring', 'plane_chromatic_ge_five'):
    if not any(f"{theorem}' {verb}" in text for verb in ('depends on axioms:', 'does not depend on any axioms')):
        raise SystemExit(f'Missing axiom audit for {theorem}')
PY
    ;;
  *) printf 'Unknown build phase %s\n' "$part" >&2; exit 2 ;;
esac
