#!/usr/bin/env bash
set -eu
if [ "$#" -ne 5 ]; then
  printf 'usage: %s CONTROL.cnf KISSAT DRAT-TRIM LRAT-CHECK NEW-DIRECTORY\n' "$0" >&2
  exit 2
fi
target=$1
solver=$2
drat=$3
lrat=$4
out=$5
test "$(sha256sum "$target" | cut -d ' ' -f 1)" = 5bcd109d3bd5d0181d33048d27503792cf798b59df847121dad0bb895a551c71
mkdir "$out"
sha256sum "$target" "$solver" "$drat" "$lrat"
rc=0
"$solver" "$target" "$out/anchor-5-8.drat" || rc=$?
test "$rc" -eq 20
"$drat" "$target" "$out/anchor-5-8.drat" -L "$out/anchor-5-8.lrat"
"$lrat" "$target" "$out/anchor-5-8.lrat"
sha256sum "$out/anchor-5-8.drat" "$out/anchor-5-8.lrat"
