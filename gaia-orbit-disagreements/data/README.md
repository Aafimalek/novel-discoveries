# Gaia data snapshots

The source astrometry and catalogue extracts in this directory are supplied under [CC BY-NC 3.0 IGO](https://creativecommons.org/licenses/by-nc/3.0/igo/). The repository's licence for code and original notes applies to those files.

This work uses measurements from ESA's Gaia mission, processed by the Gaia Data Processing and Analysis Consortium (DPAC). DPAC funding came from national institutions, particularly participants in the Gaia Multilateral Agreement. [Gaia](https://www.cosmos.esa.int/gaia) · [DPAC](https://www.cosmos.esa.int/web/gaia/dpac/consortium)

- The two CSVs retain the Gaia transit ID, original CCD index and numerical inputs after the AGIS along-scan selection. [Gaia DR4 epoch astrometry](https://doi.org/10.17876/gaia/dr.4/117)
- `nss-masks.json` gives the accepted transit and CCD indices for the catalogue solutions under comparison. [Gaia DR4 NSS epoch flags](https://doi.org/10.17876/gaia/dr.4/106)
- `dr4-catalog.json` gives rows from the two-body, multiple-orbit and acceleration products, with direct ESA Parquet URLs and hashes. [Gaia DR4 data model](https://gea.esac.esa.int/archive/documentation/GDR4/)
- `sources.json` gives the source IDs, FITS hashes, canonical numeric hashes and counts from the unfiltered source.
