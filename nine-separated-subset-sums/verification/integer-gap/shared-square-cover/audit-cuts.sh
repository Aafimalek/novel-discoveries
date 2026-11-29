#!/bin/sh
# Verify the 270 archived integer cut rows without importing an optimizer.
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
prior=$1
root=${2:-$(dirname -- "$here")}
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT HUP INT TERM
mkdir "$tmp/second"
cp "$root/shared-delta-matching-cuts/candidate-after-cut-192.json" "$tmp/second/result.json"
python3 - "$root/shared-delta-multicut/rounds.json.gz" "$here/rounds-after-162.json.gz" "$tmp" <<'PY'
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys
old, new, tmp = map(Path, sys.argv[1:])
old_blob, new_blob = old.read_bytes(), new.read_bytes()
assert sha256(old_blob).hexdigest() == "2411b3cad64e79c3994d90c948c52f10ff4c127b9ab067996d3d1573f24ecc84"
assert sha256(new_blob).hexdigest() == "b10e063a259fc9d116fdcc2f1dba5b4ac2d7b53de67e49dc8eaef81057f1e01a"
old_data = json.loads(gzip.decompress(old_blob))
new_plain = gzip.decompress(new_blob)
new_data = json.loads(new_plain)
assert new_data["cuts"][:162] == old_data["cuts"]
assert len(new_data["cuts"]) == 270
for t in old_data["trials"][2:]:
    (tmp / f"candidate-{t['round']}.json").write_text(json.dumps({"integers": t["integer_candidate"]}))
(tmp / "rounds.json").write_bytes(new_plain)
PY
python3 "$root/shared-delta-multicut/replay.py" "$prior" "$root/all-top-flip/checked/candidate.json" "$tmp/out" \
  --seed "$root/shared-delta-support/checked/result.json" \
  --seed "$tmp/second/result.json" \
  --seed "$tmp/candidate-1.json" --seed "$tmp/candidate-2.json" --audit "$tmp/rounds.json"
