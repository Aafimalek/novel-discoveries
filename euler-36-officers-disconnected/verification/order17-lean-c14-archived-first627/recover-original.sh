#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
verify=$(dirname "$here")
: "${1:?Supply a new output directory}"
: "${2:?Supply Kissat 4.0.4}"
: "${3:?Supply the pinned DRAT-trim executable}"
: "${4:?Supply the pinned lrat-check executable}"
mkdir "$1"
out=$(cd "$1" && pwd)
source="$verify/order17-lean-c14-archived-first24/c14-first24-exact-archive-checked-source.tar.gz"
echo "162cc15ba5a1a9874107fcf611db40aeccbce04f2c580d480080a6de8cc1d468  $source" | sha256sum -c -
tar -xOf "$source" c14-sorted-core.cnf >"$out/1.cnf"
echo "1250abf3c7bab4709e3c5d22c4c57b0beb833052bf308092690668e7346ceb50  $out/1.cnf" | sha256sum -c -
status=0
timeout 60 "$2" --plain "$out/1.cnf" "$out/proof.drat" >"$out/kissat.log" 2>&1 || status=$?
if [[ "$status" != 20 ]]; then
    echo "Kissat exited $status" >&2
    exit 1
fi
timeout 60 "$3" "$out/1.cnf" "$out/proof.drat" -L "$out/1.lrat" >"$out/drat-trim.log"
tr -d '\r' <"$out/drat-trim.log" | grep -x 's VERIFIED'
echo "bc70268e380895a051d8a6c2b354a3af0dd39318d2e4595b321563d85257b101  $out/1.lrat" | sha256sum -c -
timeout 60 "$4" "$out/1.cnf" "$out/1.lrat" | tee "$out/lrat-check.log"
grep -qx 'c VERIFIED' "$out/lrat-check.log"
python3 "$verify/order17-lean-c14-next-generator/generate-polarity-row.py" \
    "$out/1.cnf" "$out/1.lrat" "$out/row11673" --slot 9452 --raw-id 11673 --hint-count 580
sha256sum "$out/"{1.cnf,proof.drat,1.lrat,row11673/row11673.json}
