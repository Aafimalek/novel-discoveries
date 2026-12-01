#!/bin/bash
# Case 5 (zero overlap) backup: direct LRAT from CaDiCaL on the full CNF,
# in case drat-trim core extraction on the 1.25 GB DRAT also times out.
mkdir -p /var/tmp/claude-zero-cad && cd /var/tmp/claude-zero-cad || exit 1
T=/var/tmp/claude-tools
{
echo "=== cadical LRAT full $(date -u +%FT%TZ)"
cp /var/tmp/claude-zero/zero.cnf .
sha256sum zero.cnf
/usr/bin/time -f "cadical elapsed_s=%e peak_rss_kib=%M" $T/cadical/build/cadical -q --lrat --no-binary zero.cnf zero.lrat
echo "cadical exit=$?"
ls -la zero.lrat
/usr/bin/time -f "lrat-check elapsed_s=%e peak_rss_kib=%M" $T/drat-trim/lrat-check zero.cnf zero.lrat
echo "lrat-check exit=$?"
sha256sum zero.lrat
echo "=== done $(date -u +%FT%TZ)"
} >> pipeline.log 2>&1
