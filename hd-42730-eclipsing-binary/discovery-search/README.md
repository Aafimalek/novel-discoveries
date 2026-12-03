# How HD 42730 was found

The eclipses turned up in a blind search of the TESS sector 108 two-minute light curves (September 2026). `search_sector.py` takes the MAST download script for a sector (`tesscurl_sector_108_lc.sh` from https://archive.stsci.edu/missions/tess/download_scripts/sector/) and skips every TIC that appears in the ExoFOP-TESS TOI or CTOI lists. It then downloads each remaining light curve and runs three searches:

- a Lomb-Scargle periodogram;
- a box least-squares search for periodic dips;
- a sliding-box search for single dips lasting 2 to 10 hours, against a 2-day running median.

It writes one summary row per star and saves a 10-minute binned light curve.

```sh
curl -sSO https://archive.stsci.edu/missions/tess/download_scripts/sector/tesscurl_sector_108_lc.sh
curl -sS -o toi.csv  "https://exofop.ipac.caltech.edu/tess/download_toi.php?sort=toi&output=csv"
curl -sS -o ctoi.csv "https://exofop.ipac.caltech.edu/tess/download_ctoi.php?sort=ctoi&output=csv"
python3 search_sector.py tesscurl_sector_108_lc.sh 0 11000 s108.csv
```

The search was stopped after about 2,100 of the 10,458 non-TOI targets. HD 42730 had one of the strongest isolated single dips among them: a single-event SNR of 819, against a strongest positive excursion of 9.9. Inspection then showed it was a clean eclipse on a quiet star.

This step is provenance only. The claims in the parent README rest on `../analyze.py` and `../check_catalogs.py`.
