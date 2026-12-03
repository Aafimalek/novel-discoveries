#!/bin/sh
# Download the six TESS SPOC 2-minute light curves of HD 42730 (TIC 37500943) from MAST
# and check them against the SHA-256 hashes recorded when the analysis was run.
set -e
cd "$(dirname "$0")"
mkdir -p data
for f in $(awk '{print $2}' data_sha256.txt); do
  [ -f "data/$f" ] || curl -sS -L --fail -o "data/$f" "https://mast.stsci.edu/api/v0.1/Download/file/?uri=mast:TESS/product/$f"
done
cd data && sha256sum -c ../data_sha256.txt
