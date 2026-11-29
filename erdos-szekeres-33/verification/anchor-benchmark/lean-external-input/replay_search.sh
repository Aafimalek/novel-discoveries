#!/usr/bin/env bash
set -eu
if [ "$#" -lt 3 ]; then
  printf 'usage: %s TARGET.cnf KISSAT NEW-PROOF.drat [KISSAT-OPTION ...]\n' "$0" >&2
  exit 2
fi
target=$1
solver=$2
proof=$3
shift 3
test ! -e "$proof"
test "$(sha256sum "$target" | cut -d ' ' -f 1)" = 7f79b4e0e4186450489292b4cf823b75b0d85e7c70cae14d4ab0fbbf61cccd95
test "$("$solver" --version)" = 4.0.4
sha256sum "$target" "$solver"
rc=0
(ulimit -f 524288; timeout --signal=INT --kill-after=10s 180s nice -n 10 "$solver" "$@" "$target" "$proof") || rc=$?
printf 'exit %d\n' "$rc"
if test -e "$proof"; then
  wc -c "$proof"
  sha256sum "$proof"
fi
exit "$rc"
