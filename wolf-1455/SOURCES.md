# Inputs and search record

The [ESA Gaia archive](https://gea.esac.esa.int/archive/) supplied Gaia DR4 CSV tables on 15 December 2026. The two source IDs are 3016443153610826240 (Wolf 1455 A) and 3016443153609702912 (Wolf 1455 B).

* [A astrometric transits](https://gea.esac.esa.int/data-server/data?RETRIEVAL_TYPE=EPOCH_ASTROMETRY&ID=3016443153610826240&DATA_RELEASE=Gaia%20DR4&DATA_STRUCTURE=DATAMODEL_STANDARD&FORMAT=csv)
* [B astrometric transits](https://gea.esac.esa.int/data-server/data?RETRIEVAL_TYPE=EPOCH_ASTROMETRY&ID=3016443153609702912&DATA_RELEASE=Gaia%20DR4&DATA_STRUCTURE=DATAMODEL_STANDARD&FORMAT=csv)
* [A velocities](https://gea.esac.esa.int/data-server/data?RETRIEVAL_TYPE=EPOCH_PARAMETERS_RVS_SINGLE&ID=3016443153610826240&DATA_RELEASE=Gaia%20DR4&DATA_STRUCTURE=DATAMODEL_STANDARD&FORMAT=csv)
* [B velocities](https://gea.esac.esa.int/data-server/data?RETRIEVAL_TYPE=EPOCH_PARAMETERS_RVS_SINGLE&ID=3016443153609702912&DATA_RELEASE=Gaia%20DR4&DATA_STRUCTURE=DATAMODEL_STANDARD&FORMAT=csv)
* [B photometry](https://gea.esac.esa.int/data-server/data?RETRIEVAL_TYPE=EPOCH_PHOTOMETRY&ID=3016443153609702912&DATA_RELEASE=Gaia%20DR4&DATA_STRUCTURE=DATAMODEL_STANDARD&FORMAT=csv)
* [TESS sector 6 light curve](https://mast.stsci.edu/api/v0.1/Download/file?uri=mast:TESS/product/tess2018349182500-s0006-0000000388905209-0126-s_lc.fits)
* [TESS sector 32 light curve](https://mast.stsci.edu/api/v0.1/Download/file?uri=mast:TESS/product/tess2020324010417-s0032-0000000388905209-0200-s_lc.fits)

The TESS search used TIC 388905209. These are SPOC two-minute light curves from MAST. All data files are pinned by SHA-256. Run the following ADQL at [ESA TAP](https://gea.esac.esa.int/tap-server/tap/sync) to reproduce the two orbital tables, the field and the multiplicity lookup respectively. Row order can change.

```sql
SELECT * FROM gaiadr4.nss_two_body_orbit WHERE source_id IN (3016443153610826240,3016443153609702912)
SELECT * FROM gaiadr4.nss_multiple_orbits WHERE source_id IN (3016443153610826240,3016443153609702912)
SELECT source_id,ra,dec,parallax,parallax_error,pmra,pmdec,pmra_error,pmdec_error,phot_g_mean_mag,bp_rp,radial_velocity,radial_velocity_error,ruwe FROM gaiadr4.gaia_source WHERE 1=CONTAINS(POINT('ICRS',ra,dec),CIRCLE('ICRS',83.7907,-7.4238,0.02))
SELECT * FROM gaiadr4.nss_multiplicity WHERE source_id IN (3016443153610826240,3016443153609702912)
```

The exploratory triage started with the following wider query. We considered close sky pairs within 150 arcseconds whose reported parallaxes differed by less than four combined standard errors, separated by more than one arcsecond, with sky-plane velocity difference below 5 km/s calculated at the first source's distance, and both multiple-orbit significance fields above five. This was a search for promising systems, not a complete census. The initial two entries in each pair are resolved sources. Acceleration terms alone were insufficient evidence for additional bodies. Wolf 1455 was selected after also examining the available two-body solutions.

```sql
SELECT m.source_id,m.solution_type,m.period,m.period_error,m.period2,m.period2_error,m.eccentricity,m.eccentricity2,m.semi_amplitude_primary,m.semi_amplitude_primary2,m.semi_amplitude_secondary,m.significance,m.flags,m.gof,m.center_of_mass_velocity,m.center_of_mass_velocity_error,g.ra,g.dec,g.parallax,g.parallax_error,g.pmra,g.pmdec,g.pmra_error,g.pmdec_error,g.phot_g_mean_mag,g.bp_rp FROM gaiadr4.nss_multiple_orbits AS m JOIN gaiadr4.gaia_source AS g ON g.source_id=m.source_id WHERE g.parallax>0
```

The [SIMBAD TAP](https://simbad.cfa.harvard.edu/simbad/sim-tap) lookups for ids.csv and prior.csv were

```sql
SELECT b.main_id,i.id FROM basic as b JOIN ident AS i ON i.oidref=b.oid WHERE b.main_id LIKE 'Wolf 1455%'
SELECT b.main_id,r.bibcode,r.title FROM basic AS b JOIN has_ref AS h ON b.oid=h.oidref JOIN ref AS r ON h.oidbibref=r.oidbib WHERE b.main_id LIKE 'Wolf 1455%'
```

Searches used both IDs, Wolf 1455, LDS 845, WDS J05351-0726, TIC 388905209 and the 2MASS identifiers. Neither source ID matched the [244-system candidate list](https://github.com/ipaulsmith/tyc7188-gaia-dr4-search/blob/main/candidates_final.csv) at file SHA-256 `a8a54b192221a5e2df9c9cdc046839e0da069df2e5ca52284738c10ed9f0f1da`. Literature and cross-identification searches are incomplete measures of priority.

## Spectra and supporting references

The Gaia DR4 DataLink requests for [A](https://gea.esac.esa.int/data-server/data?RETRIEVAL_TYPE=EPOCH_SPECTRUM_RVS&ID=3016443153610826240&DATA_RELEASE=Gaia%20DR4&DATA_STRUCTURE=DATAMODEL_STANDARD&FORMAT=csv) and [B](https://gea.esac.esa.int/data-server/data?RETRIEVAL_TYPE=EPOCH_SPECTRUM_RVS&ID=3016443153609702912&DATA_RELEASE=Gaia%20DR4&DATA_STRUCTURE=DATAMODEL_STANDARD&FORMAT=csv) return ZIP archives of CSV files. [extract.py](extract.py) checks the source IDs and wavelength grid, then retains the normalized fluxes and transit keys in stable order. Column f0 is 846 nm, and each subsequent column adds 0.025 nm through f960. A second retrieval reproduced both flux file hashes. To repeat the network check separately, run

```sh
python extract.py replay
python -c "from pathlib import Path as P; assert all((P('replay')/x.name).read_bytes()==x.read_bytes() for x in P('data').glob('*-flux.csv'))"
```

See the Gaia DR4 documentation on [epoch astrometry](https://gea.esac.esa.int/archive/documentation/GDR4/Gaia_archive/chap_datamodel/sec_dm_astrometry/ssec_dm_epoch_astrometry.html), [RVS spectra](https://gea.esac.esa.int/archive/documentation/GDR4/Gaia_archive/chap_datamodel/sec_dm_spectroscopy/ssec_dm_rvs_epoch_spectrum.html) and [transit velocities](https://gea.esac.esa.int/archive/documentation/GDR4/Gaia_archive/chap_datamodel/sec_dm_spectroscopy/ssec_dm_rvs_epoch_parameters_single.html). The three calcium centers at 850.035, 854.444 and 866.452 nm follow [Viswanathan et al. (2024), Table 1](https://pure.rug.nl/ws/portalfiles/portal/963000987/aa47944-23.pdf#page=8).

The four ESA TAP queries above correspond to `wolf-nss.csv`, `wolf-mult.csv`, `cone.csv` and `membership.csv` in order. The first two SIMBAD extracts record cross-identifications and the associated bibliography as returned on the search date. The wider search and external candidate list provide context for the selection. Neither is needed to replay the object-level calculation. An incomplete catalog or a reference indexed under a different name can conceal prior work.

## Credit

See Gaia Collaboration, [The Gaia mission (2016)](https://doi.org/10.1051/0004-6361/201629272) and [Gaia Data Release 4. Content and Properties (2026)](https://arxiv.org/abs/2612.06191), and the DR4 papers on [astrometry](https://arxiv.org/abs/2612.03167), [epoch spectra and velocities](https://arxiv.org/abs/2612.04042) and [spectral deblending](https://arxiv.org/abs/2612.06128). See also the [DR4 credit instructions](https://gea.esac.esa.int/archive/documentation/GDR4/Miscellaneous/sec_credit_and_citation_instructions/).

This work has made use of data from the European Space Agency (ESA) mission [Gaia](https://www.cosmos.esa.int/gaia), processed by the Gaia Data Processing and Analysis Consortium ([DPAC](https://www.cosmos.esa.int/web/gaia/dpac/consortium)). Funding for the DPAC has been provided by national institutions, in particular the institutions participating in the Gaia Multilateral Agreement. Credit ESA/Gaia/DPAC. See [Gaia data credits](https://www.cosmos.esa.int/web/gaia/credits) and [DR4 overview](https://gaia.aip.de/cms/data/gdr4/). This work also used NASA TESS mission data from the Mikulski Archive for Space Telescopes and SIMBAD, operated at CDS, Strasbourg, France. Archive data retain their source terms.

## Ground and space follow-up

All inputs were obtained on 15 December 2026. The raw survey products retain their archive terms. The [search program](archives.py) encodes the successful radial-velocity and imaging coverage queries. Use [data.sha256](data.sha256) for the saved responses. Counts of zero refer to these particular selections only.

* [ESO NGTS release 2](https://www.eso.org/qi/catalog/show/342) supplies source NGTSJ053509.7-072525 in NG0531-0826A. At [ESO TAP](https://archive.eso.org/tap_cat/sync) use the queries below with CSV output, a 100,000-row cap per request and each time interval separately. The three responses total 194,551 rows and match NPTS_TOTAL. The photometric source overlaps both stars. The source catalog lists A's 2MASS identifier and a different Gaia DR2 identifier. We make no one-to-one assignment. Credit the NGTS team and ESO Science Archive Facility.
* [NASA/IPAC IRSA TAP](https://irsa.ipac.caltech.edu/TAP/sync) provided the 2MASS point sources and the ZTF object list. Query the latter using `select top 100 * from ztf_objects_dr23 where 1=contains(point('ICRS',ra,dec),circle('ICRS',83.7907,-7.4238,0.004))`. The two g-band series near B are [field 356](https://irsa.ipac.caltech.edu/cgi-bin/ZTF/nph_light_curves?ID=356114400012566&FORMAT=csv) and [field 1401](https://irsa.ipac.caltech.edu/cgi-bin/ZTF/nph_light_curves?ID=1401107300016051&FORMAT=csv). Their catalogs and epoch counts can differ across releases. We use the saved epoch files. Credit the [Zwicky Transient Facility](https://irsa.ipac.caltech.edu/Missions/ztf.html) at Palomar Observatory and the [Two Micron All Sky Survey](https://irsa.ipac.caltech.edu/Missions/2mass.html), a joint project of the University of Massachusetts and IPAC/Caltech supported by NASA and NSF.
* [TESS sector 98, MIT Quick-Look Pipeline](https://mast.stsci.edu/api/v0.1/Download/file?uri=mast:HLSP/qlp/s0098/0000/0003/8890/5209/hlsp_qlp_tess_ffi_s0098-0000000388905209_tess_v01_llc.fits) and two SPOC target pixel files are from NASA TESS via MAST. We retain the QLP file and the sufficient spatial moments of the two pixel products for this test. See [raw pixel hashes](pixels.txt) and [exact conversion](pixels.py). Run `python pixels.py ../pixel-cache` to download both original files and compare the moments. The optional `--build` flag regenerates the two NPZ files. The offline replay only needs the compressed moments. They preserve the measured total flux and first moments, pointing, median background, reference centroids and projected separation, with no per-cadence image reconstruction possible.

```sql
select * from safcat.NGTS_SOURCE_CAT_V2 where SOURCE_ID='NGTSJ053509.7-072525'
select HJD,SYSFLUX,FLUX_ERR,FLAG from safcat.NGTS_LC_V2 where SOURCE_ID='NGTSJ053509.7-072525' AND HJD<2457340
select HJD,SYSFLUX,FLUX_ERR,FLAG from safcat.NGTS_LC_V2 where SOURCE_ID='NGTSJ053509.7-072525' AND HJD>=2457340 AND HJD<2457400
select HJD,SYSFLUX,FLUX_ERR,FLAG from safcat.NGTS_LC_V2 where SOURCE_ID='NGTSJ053509.7-072525' AND HJD>=2457400
select * from fp_psc where 1=contains(point('ICRS',ra,dec),circle('ICRS',83.7907,-7.4238,0.004))
```

## Companion masses and additional spectroscopy

On 15 December 2026 we requested CSV from [ESA TAP](https://gea.esac.esa.int/tap-server/tap/sync) for the first two statements and [Data Central TAP](https://datacentral.org.au/vo/tap/sync) for the remaining three. In order the archived results under data are nss_masses.csv, rvs_two_body_orbit.csv, galmainspectable.csv, galmainstartable.csv and galbox.csv. Only the first returned rows. Empty GALAH DR4 selections do not exclude observations in another release or archive.

```sql
SELECT * FROM gaiadr4.nss_masses WHERE source_id IN (3016443153610826240,3016443153609702912)
SELECT * FROM gaiadr4.rvs_two_body_orbit WHERE source_id IN (3016443153610826240,3016443153609702912)
SELECT * FROM galah_dr4.mainspectable WHERE gaiadr3_source_id IN (3016443153610826240,3016443153609702912)
SELECT * FROM galah_dr4.mainstartable WHERE gaiadr3_source_id IN (3016443153610826240,3016443153609702912)
SELECT * FROM galah_dr4.mainspectable WHERE ra BETWEEN 83.78 AND 83.80 AND dec BETWEEN -7.435 AND -7.41
```

Read the [Gaia mass fields](https://gea.esac.esa.int/archive/documentation/GDR4/Gaia_archive/chap_datamodel/sec_dm_non--single_stars/ssec_dm_nss_masses.html), [processing assumptions](https://gea.esac.esa.int/archive/documentation/GDR4/Data_analysis/chap_cu4nss/sec_cu4nss_masses/ssec_cu4nss_masses_processing.html) and [DR4 known issues](https://www.cosmos.esa.int/web/gaia/dr4-known-issues). Credit ESA/Gaia/DPAC and the GALAH survey via Data Central. The Gaia model for B already uses a lower estimate of the inner system mass for the outer orbit (MultipleLower, flag MA). The two rows are dependent. The SB1 lower field assumes an edge-on orbit. The outer upper field is conditional on the adopted light model. A uses an alternative orbital solution (flag A). Its lower and upper fields follow different assumed flux ratios, 0 and 0.87. The reported low-mass HR diagram score 0.002824 uses model weights and cannot be interpreted as the probability of a five-star system.
