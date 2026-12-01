#!/usr/bin/env bash
# Preserve the frozen replay and apply the shared Windows memory limit externally.
set -euo pipefail

if (( $# != 2 )); then
  echo 'usage: replay-clean-guarded.sh EXTRACTED_SOURCE LEAN_BIN' >&2
  exit 2
fi
stage=$(realpath "$1")
export NINE_PROOF_LEAN=$(realpath "$2")
export NINE_PROOF_REAL_TIMEOUT=$(command -v timeout)
export NINE_PROOF_POWERSHELL=/mnt/c/Windows/System32/WindowsPowerShell/v1.0/powershell.exe
: "${MATHLIB_LEAN_PATH:?set the pinned Mathlib and dependency paths}"
cd "$stage"
echo '7c77b4309386a32ebdc0893f46d91253bee04c15de7e761f84b73e5c478102de  replay-clean.sh' | sha256sum --strict -c -
exec 9>../clean149.lock
flock -n 9
exec 8>&2

shim=$(mktemp -d ../clean149-gate.XXXXXX)
shim=$(realpath "$shim")
cleanup() {
  rm -f "$shim/timeout" "$shim/lean-strict"
  rmdir "$shim"
}
trap cleanup EXIT

# Gate the timeout itself so waiting for memory never spends the Lean limit.
cat > "$shim/timeout" <<'SH'
#!/usr/bin/env bash
set -euo pipefail
while true; do
  kb=$("$NINE_PROOF_POWERSHELL" -NoLogo -NoProfile -NonInteractive -Command \
    '(Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory' </dev/null | tr -d '\r\n ')
  [[ $kb =~ ^[0-9]+$ ]] || { echo 'Cannot read Windows FreePhysicalMemory' >&2; exit 3; }
  if (( kb >= 2500000 )); then
    break
  fi
  printf 'Windows FreePhysicalMemory %s KB. Waiting 60 seconds.\n' "$kb" >&8
  sleep 60
done
exec "$NINE_PROOF_REAL_TIMEOUT" "$@" </dev/null
SH

cat > "$shim/lean-strict" <<'SH'
#!/usr/bin/env bash
set -euo pipefail
exec nice -n 10 "$NINE_PROOF_LEAN" -DwarningAsError=true "$@"
SH
chmod +x "$shim/timeout" "$shim/lean-strict"
export PATH="$shim:$PATH"
export LEAN="$shim/lean-strict" MEMORY_MB=2450

sha256sum "$NINE_PROOF_LEAN" SHA256SUMS BUILD_ORDER.txt
version=$(timeout 20 "$NINE_PROOF_LEAN" --version)
printf '%s\n' "$version"
[[ $version == *'version 4.36.0'* && $version == *'611c117b'* ]]
printf 'Mathlib and dependency objects: %s\n' "$MATHLIB_LEAN_PATH"
printf 'Strict frozen replay, Lean -j1 -M2450 -DwarningAsError=true, RESUME=%s\n' "${RESUME:-0}"
bash replay-clean.sh

python3 - <<'PY'
from pathlib import Path
import re

audit = Path('replay-logs/final-audit.log').read_text()
name = 'NineSeparatedSubsetSums.separated_nine_at_least_149'
match = re.search(r"^'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]$", audit, re.M)
required = {'propext', 'Classical.choice', 'Quot.sound'}
if match is None or set(map(str.strip, match[1].split(','))) != required:
    raise SystemExit('Final theorem axiom audit differs from the pinned audit')
print(f'{name}: final axiom audit passed.')
PY
