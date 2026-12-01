#!/usr/bin/env bash
# Usage: replay_raw_bridge.sh LEAN_BIN FORMULA_BUILD BRIDGE_BUILD [MODULE...]
set -euo pipefail

if (( $# < 3 )); then
  echo "usage: replay_raw_bridge.sh LEAN_BIN FORMULA_BUILD BRIDGE_BUILD [MODULE...]" >&2
  exit 2
fi
lean=$(realpath "$1")
formula=$(realpath "$2")
bridge=$(realpath "$3")
shift 3
here=$(cd "$(dirname "$0")" && pwd)
cd "$bridge"
sha256sum -c source.sha256
cp "$here/G510GraphBridge.lean" "$bridge/G510GraphBridge.lean"
export LEAN_PATH="$bridge:$formula:${LEAN_PATH:-}"
sha256sum "$lean" "$formula/G510Edges.olean" "$formula/ColourCNF.olean" \
  "$formula/G510ProofCore.olean" > dependencies.current
if [[ -f dependencies.sha256 ]]; then
  cmp dependencies.sha256 dependencies.current
else
  cp dependencies.current dependencies.sha256
fi
if (( $# == 0 )); then
  mapfile -t modules < build-order.txt
  set -- "${modules[@]%.lean}" G510GraphBridge
fi
for module in "$@"; do
  [[ "$module" =~ ^G510(Raw(Base|Bridge|Band[0-9]+)|GraphBridge)$ ]]
  if [[ -f "$module.checked" ]] && sha256sum -c "$module.checked"; then
    continue
  fi
  python3 -u "$here/g510_memory.py"
  /usr/bin/time -f 'elapsed_s=%e peak_rss_kib=%M exit=%x' timeout 150 nice -n 10 \
    "$lean" -j1 -M2450 -DwarningAsError=true -R "$bridge" -o "$module.olean" "$module.lean"
  sha256sum "$module.lean" "$module.olean" | tee "$module.checked"
done
