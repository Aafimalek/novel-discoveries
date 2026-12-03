#!/bin/sh
# Download the ASAS-3 (2000-2009) and SuperWASP (2006-2008) light curves of HD 42730 and check hashes.
set -e
cd "$(dirname "$0")"
curl -sS --fail -o asas3.txt "https://www.astrouw.edu.pl/cgi-asas/asas_cgi_get_data?061105-2848.3,asas3"
curl -sS --fail -o wasp1.csv "https://wasp.cerit-sc.cz/csv?object=1SWASP%20J061105.46-284819.8"
sha256sum -c archival_sha256.txt
