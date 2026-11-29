#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
verify=$(dirname "$here")
: "${1:?Supply a new output directory}"
: "${2:?Supply lrat-check built at DRAT-trim 2e3b2dc0ecf938addbd779d42877b6ed69d9a985}"
mkdir "$1"
out=$(cd "$1" && pwd)
checker=$(realpath "$2")
source="$verify/order17-lean-c14-archived-first24/c14-first24-exact-archive-checked-source.tar.gz"
echo "162cc15ba5a1a9874107fcf611db40aeccbce04f2c580d480080a6de8cc1d468  $source" | sha256sum -c -
tar -xOf "$source" c14-sorted-core.cnf >"$out/separate.cnf"
python3 "$here/extract-clause-order.py" \
    "$verify/order17-lean-c14-global-first48/c14-global-first48-checked-source.tar.gz" \
    "$out/separate.cnf" "$out/learned.cnf"
g++ -O2 -Wall -Wextra -pedantic -std=c++17 "$here/rederive-rup.cpp" -o "$out/rederive-rup"
timeout 60 "$out/rederive-rup" "$out/separate.cnf" "$out/learned.cnf" "$out/separate.lrat"
echo "87909781aa24e6dad6d4b9dc1fe73d23257170b025bcd898a6dddb535bd1cd73  $out/separate.lrat" | sha256sum -c -
timeout 60 "$checker" "$out/separate.cnf" "$out/separate.lrat" | tee "$out/lrat-check.log"
grep -qx 'c VERIFIED' "$out/lrat-check.log"
sha256sum "$out/separate.cnf" "$out/learned.cnf" "$out/separate.lrat"
