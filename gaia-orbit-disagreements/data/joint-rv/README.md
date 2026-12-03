# HD 111232 velocities and external comparison

The raw snapshots include the radial-velocity [CORALIE](https://doi.org/10.1051/0004-6361:20034250) and [MIKE](https://doi.org/10.1088/0004-637X/693/2/1424) tables served by the NASA Exoplanet Archive and two HARPS reductions. Their exact source URLs and hashes are in [rv-sources.json](rv-sources.json). The MIKE source lists dates from 1998 to 2001. The [observatory's instrument history](https://ebps.carnegiescience.edu/telescopes/magellan-telescope) places installation in November 2002, and [the observing program](https://doi.org/10.1088/0004-637X/711/2/1229) dates the start of acquisition to December 2002. We retain those 15 points for audit and exclude them from orbital inference. No dates were shifted to force agreement.

The ESO Science Archive Facility HARPS radial-velocity catalogue is available under [DOI 10.18727/archive/33](https://doi.org/10.18727/archive/33). The TAP endpoint is [archive.eso.org/tap_cat/sync](https://archive.eso.org/tap_cat/sync). Set REQUEST to doQuery, LANG to ADQL, FORMAT to csv and QUERY to the following.

```sql
SELECT raw_dpid,main_id_simbad,tel_object,date_obs,drs_bjd,drs_ccf_rvc,
       drs_dvrms,drs_mask,ins_mode,drs_snr,drs_ccf_fwhm,drs_version_number
FROM safcat.HARPS_RVCAT_V1
WHERE 1=CONTAINS(POINT('ICRS',ra_simbad,dec_simbad),CIRCLE('ICRS',192.21564,-68.42515,0.0083333))
ORDER BY drs_bjd
```

All 91 returned spectra have the same SIMBAD identifier and use the G2 mask in HAM mode. The corrected SERVAL velocities are from [Trifonov et al. 2020](https://doi.org/10.1051/0004-6361/201936686), via the CDS VizieR catalogue. The 58 common exposures are joined by the original DRS timestamps to within 8.64 seconds. The second velocity table replaces those exposures and retains the later DRS measurements, with median pre- and post-fibre zero point alignment. The two reductions share the same spectra where they overlap. The late-epoch test instead withholds all velocity data acquired from 2019 onward.

The DRS barycentric dates are converted from UTC to TDB, as checked against the published original and corrected timestamp columns. The CORALIE table does not specify which time standard its BJD uses. A minute-scale ambiguity is negligible here. Velocity sources preserve their original terms. The Hipparcos cross-check uses [Brandt's HGCA](https://doi.org/10.3847/1538-4365/abf93c) from the [CDS table](https://vizier.cfa.harvard.edu/viz-bin/asu-tsv?-source=J%2FApJS%2F254%2F42%2Fcatalog&HIP=62534&-out.all=1&-out.max=5). It uses the calibrated Hipparcos minus Hipparcos–Gaia contrast and effective observing epochs. That is an approximate prediction check because the inner orbit has a period comparable to the Hipparcos mission duration.
