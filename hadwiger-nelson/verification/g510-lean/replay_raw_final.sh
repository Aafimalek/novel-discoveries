#!/usr/bin/env bash
# Usage: replay_raw_final.sh [--plan] LEAN_BIN FORMULA_BUILD BRIDGE_BUILD OVERLAY
set -euo pipefail

plan=0
if [[ ${1:-} == --plan ]]; then plan=1; shift; fi
if (( $# != 4 )); then
  echo 'usage: replay_raw_final.sh [--plan] LEAN_BIN FORMULA_BUILD BRIDGE_BUILD OVERLAY' >&2
  exit 2
fi
lean=$(realpath "$1")
formula=$(realpath "$2")
bridge=$(realpath "$3")
overlay=$(realpath -m "$4")
here=$(cd "$(dirname "$0")" && pwd)

cd "$bridge"
sha256sum --status -c source.sha256 dependencies.sha256
cmp dependencies.sha256 <(sha256sum "$lean" "$formula/G510Edges.olean" \
  "$formula/ColourCNF.olean" "$formula/G510ProofCore.olean")
pending=()
for module in G510RawBase G510GraphBridge G510RawBand{00..31} G510RawBridge; do
  if [[ ! -f $module.checked ]] || ! sha256sum --status -c "$module.checked" || \
      ! cmp -s "$module.checked" <(sha256sum "$module.lean" "$module.olean"); then
    pending+=("$module")
  fi
done
echo "Raw bridge receipts: $((35 - ${#pending[@]}))/35."
if (( ${#pending[@]} )); then
  printf 'Pending raw bridge modules: %s\n' "${pending[*]}"
fi

cd "$formula"
sha256sum --status -c TowerArithmetic.olean.sha256 G510Edges.olean.sha256
proof_status=0
python3 -B - "$here" "$formula" "$lean" <<'PY' || proof_status=$?
import json
from pathlib import Path
import sys

here, stage, lean = map(Path, sys.argv[1:])
sys.path.insert(0, str(here))
from replay_g510 import PINNED_LINUX_VERSION, PINS, audit, sha_file

manifest = json.loads((stage / "manifest.json").read_bytes())
core, trace, additions = PINS[510]
if ((manifest["core_sha256"], manifest["trace_sha256"], manifest["lean"]) !=
        (core, trace, PINNED_LINUX_VERSION)):
    raise SystemExit("unexpected G510 input or toolchain in proof manifest")
for name, expected in manifest["sources"].items():
    if sha_file(stage / name) != expected:
        raise SystemExit(f"unexpected proof source hash for {name}")
units = manifest["units"]
if (len(units) != 65 or units[-1]["module"] != "G510KernelTerminal" or
        units[-1]["additions"] != additions or units[-1]["audit"] != "HN.G510.coreUnsat"):
    raise SystemExit("unexpected G510 proof schedule")
receipts = {}
journal = stage / "commands.jsonl"
if journal.is_file():
    for line in journal.read_text(encoding="utf-8").splitlines():
        receipt = json.loads(line)
        receipts[receipt["module"]] = receipt
pending = []
for unit in units:
    name = unit["module"]
    obj = stage / f"{name}.olean"
    source = stage / f"{name}.lean"
    command = list(map(str, [lean, "-j1", "-M2450", "-DwarningAsError=true",
                             "-R", stage, "-o", obj, source]))
    receipt = receipts.get(name)
    if (receipt is None or receipt["exit"] or receipt["command"] != command or
            not obj.is_file() or sha_file(obj) != receipt["olean_sha256"]):
        pending.append(name)
    else:
        audit(unit, (stage / receipt["log"]).read_text(encoding="utf-8"))
print(f"LRAT proof receipts: {len(units) - len(pending)}/{len(units)}.")
if pending:
    print(f"First pending LRAT module: {pending[0]}.")
    sys.exit(3)
PY

if (( plan )); then
  if (( proof_status != 0 && proof_status != 3 )); then exit "$proof_status"; fi
  sha256sum "$here/G510RealRoots.lean" "$here/RealTowerSoundness.lean" \
    "$here/G510RealEdges.lean" "$here/G510PlaneBridge.lean" "$here/G510RawFinal.lean"
  exit 0
fi
if (( ${#pending[@]} || proof_status )); then
  echo 'Finish the raw bridge and LRAT replay before launching final composition.' >&2
  exit 1
fi

export LEAN_PATH="$overlay:$bridge:$formula:${LEAN_PATH:?set the pinned Linux Lean dependency objects}"
mkdir -p "$overlay"
cd "$overlay"
exec 9>g510-raw-final.lock
flock -n 9
for module in G510RealRoots RealTowerSoundness G510RealEdges G510PlaneBridge G510RawFinal; do
  if [[ -f $module.lean ]]; then
    cmp "$here/$module.lean" "$module.lean"
  else
    cp "$here/$module.lean" "$module.lean"
  fi
  python3 -u "$here/g510_memory.py"
  /usr/bin/time -f 'elapsed_s=%e peak_rss_kib=%M exit=%x' timeout 150 nice -n 10 \
    "$lean" -j1 -M2450 -DwarningAsError=true -R "$overlay" -o "$module.olean" "$module.lean" \
    2>&1 | tee "$module.log"
  sha256sum "$module.lean" "$module.olean" | tee "$module.checked"
done

python3 -B - <<'PY'
from pathlib import Path
import re

wanted = {"PlaneColouring.exists_real_mul_self", "PlaneColouring.sq_lightweightSqrt",
          "PlaneColouring.real_sq_dist_of_towerUnitTest", "HN.G510.real_edges_unit",
          "HN.G510.no_four_colour_plane_of_graph", "HN.G510.RawBridge.core_subsumed",
          "HN.G510.coreUnsat", "HN.G510.no_four_colouring_via_raw",
          "HN.G510.unit_distance_plane_requires_five"}
allowed = {"propext", "Classical.choice", "Quot.sound"}
pattern = r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
for module in ("G510RealRoots", "RealTowerSoundness", "G510RealEdges", "G510PlaneBridge", "G510RawFinal"):
    for theorem, axioms in re.findall(pattern, Path(f"{module}.log").read_text()):
        extra = set(axioms.replace(" ", "").split(",")) - allowed - {""}
        if extra:
            raise SystemExit(f"Unexpected axioms in {theorem}: {extra}")
        wanted.discard(theorem)
if wanted:
    raise SystemExit(f"Missing theorem audits: {sorted(wanted)}")
print("All nine geometry and composition axiom audits passed.")
PY
