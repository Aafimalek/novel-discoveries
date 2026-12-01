#!/usr/bin/env bash
# Compile a staged case (see stage.py) module by module into OUT_DIR.
# usage: bash build-case.sh OUT_DIR STAGE_DIR [FIRST_MODULE]
# BUILD_SCRIPT=build-wsl.sh selects the WSL toolchain (default build.sh, Windows).
# OUT_DIR must already contain LatinGap, SmallRelabel and SmallSemantics objects.
# With FIRST_MODULE, modules before it in build-order.txt are skipped (resume).
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
OUT=$1; STAGE=$(cd "$2" && pwd); FIRST=${3:-}
specs=()
skip=${FIRST:+1}
while IFS= read -r m; do
  m=${m%$'\r'}
  [ -n "$m" ] || continue
  if [ -n "$skip" ] && [ "$m" != "$FIRST" ]; then continue; fi
  skip=
  specs+=("$m=$STAGE/$m.lean")
done < "$STAGE/build-order.txt"
echo "manifest $(sha256sum "$STAGE/manifest.json" | cut -d' ' -f1)"
for f in "$STAGE"/*.lean "$STAGE"/*.lrat "$STAGE"/core.cnf; do
  echo "source $(sha256sum "$f" | cut -d' ' -f1) $(basename "$f")"
done
bash "$HERE/${BUILD_SCRIPT:-build.sh}" "$OUT" "${specs[@]}"
