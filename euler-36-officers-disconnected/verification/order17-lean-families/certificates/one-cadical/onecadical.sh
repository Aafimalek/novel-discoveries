#!/bin/bash
# Case 4 (single overlap): drat-trim timed out on the 1.4 GB kissat DRAT.
# CaDiCaL 2.1.3 writes LRAT directly, so no drat-trim conversion is needed.
cd /var/tmp/claude-one || exit 1
T=/var/tmp/claude-tools
{
echo "=== cadical LRAT $(date -u +%FT%TZ)"
sha256sum sorted.cnf
/usr/bin/time -f "cadical elapsed_s=%e peak_rss_kib=%M" $T/cadical/build/cadical -q --lrat --no-binary sorted.cnf sorted.cadical.lrat
echo "cadical exit=$?"
ls -la sorted.cadical.lrat
/usr/bin/time -f "lrat-check elapsed_s=%e peak_rss_kib=%M" $T/drat-trim/lrat-check sorted.cnf sorted.cadical.lrat
echo "lrat-check exit=$?"
sha256sum sorted.cadical.lrat
echo "=== done $(date -u +%FT%TZ)"
} >> pipeline.log 2>&1
