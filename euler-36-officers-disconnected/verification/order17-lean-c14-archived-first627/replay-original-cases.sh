#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cases_dir="$here/../order17-exact/all-low-pairs-used"
: "${1:?Supply a new output directory}"
: "${2:?Supply Kissat 4.0.4}"
: "${3:?Supply DRAT-trim at 2e3b2dc0ecf938addbd779d42877b6ed69d9a985}"
mkdir "$1"
out=$(cd "$1" && pwd)
solver=$(realpath "$2")
checker=$(realpath "$3")
labels=(aus-0111_1012_2201_3320 aus-0111_1012_2203_3310 aus-0111_1012_2203_3320 aus-0111_1022_2203_3330)
proofs=(
    12c563eecad82e44ad77f0c18f6ca045d1cbcdde62c338523b9a3f9e9b5e2628
    2cc8f89ef525478269bed5aed1d97a547ae1397c4fc80ad394537ca8105e5779
    950652a1f80603560f63ca26058d7b739bba7993d026fa4f8528bc408ae3bd4b
    e2e5b7442781b3122de12642360d610bf1959b4b0139dafc786fbe66ae79fe04
)
for i in "${!labels[@]}"; do
    target="$out/c$((14 + i))"
    python3 "$cases_dir/generate.py" "${labels[i]}" "$target.cnf"
    status=0
    timeout 60 "$solver" "$target.cnf" "$target.drat" >"$target.solve.log" 2>&1 || status=$?
    if [[ "$status" != 20 ]]; then
        echo "${labels[i]} solver exited $status" >&2
        exit 1
    fi
    echo "${proofs[i]}  $target.drat" | sha256sum -c -
    timeout 60 "$checker" "$target.cnf" "$target.drat" -c "$target.core.cnf" \
        -L "$target.original.lrat" >"$target.verify.log" 2>&1
    tr -d '\r' <"$target.verify.log" | grep -x 's VERIFIED'
    sha256sum "$target.cnf" "$target.drat" "$target.core.cnf" "$target.original.lrat"
done
