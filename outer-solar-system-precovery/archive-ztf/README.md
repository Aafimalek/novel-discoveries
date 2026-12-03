# Independent 2022 search in ZTF

**Status: reproducible computation.** IRSA's Moving Object Search Tool returned 215 distinct ZTF science quadrants for the predicted track of 2023 PZ4 from 1 June through 30 November 2022. There were **zero matches on 15 September UTC**, the date of the DECam candidate, and one on 16 September. The fresh MPC observation response matched the pinned 21-position catalog byte for byte. [IRSA Moving Object Search Tool](https://irsa.ipac.caltech.edu/applications/MOST/MOSTProgramInterface.html) · [MPC observation API](https://docs.minorplanetcenter.net/tutorials/notebooks/mpc_tutorial_api_observations/)

We requested 120-arcsecond science-minus-reference cutouts for all 215 matches. IRSA returned 59 FITS images. Other requests encountered unavailable products or server errors. Fifty-four cutouts passed the pixel and seeing checks, including the 16 September exposure. The search position in every image came from the fit to the official MPC positions and the three 2019 candidates. The September 2022 DECam measurement was withheld from that orbit. Times use the ZTF exposure midpoint and the Palomar topocentric position. [ZTF product definitions](https://irsa.ipac.caltech.edu/docs/program_interface/ztf_metadata.html) · [The independent orbit](../archive-2019/gaia-plate-orbit-crosscheck.json)

The measurement fits a Gaussian with the FITS seeing and a local constant background without moving the center. The same measurement is applied at 112 sky offsets within 30 arcseconds. We normalize each exposure using the median and median absolute deviation of the controls, average exposures within each UTC date and filter, then average the dates. For each band we compare the target against those same offset tracks and repeat on alternating dates.

| Band | Distinct UTC dates | Control tracks at least as positive as the target |
| --- | ---: | ---: |
| g | 28 | 34 / 112 |
| r | 16 | 52 / 112 |
| i | 7 | 34 / 112 |

No band yielded a repeatable excess. The largest target excess over the control median in any full or split stack was **1.25 control-scale units**. The FITS science-image limits, combined assuming independent noise and optimal weights, give ideal benchmarks of **22.76 g**, **22.38 r**, and **21.52 i**. These estimates describe the science-image noise before subtraction. The other 156 quadrants and the actual completeness of the difference-image search remain untested. The DECam source remains a single-exposure candidate. [ZTF image metadata](https://irsa.ipac.caltech.edu/onlinehelp/ztf/ztf/results.html)

## Replay

The project requirements and orbit input setup are described in the [parent README](../README.md) and [orbit paper](../paper/september-2022-precovery.md). Run the commands from `outer-solar-system-precovery`. Put the pinned JPL ephemeris, gravity model and MPC observatory files used by the existing orbit replay in `orbit-inputs`. Copy the [I41 station file](station-I41.json) there. The fixed-width MOST response is preserved with trailing whitespace removed. The recorded results include all 59 cutout hashes and the controls used for each night.

```sh
python archive-ztf/download_ztf.py archive-ztf/ztf-most-2022.tbl ztf-cutouts --reference archive-ztf/results.json
python verify_pz4_ztf.py --cutouts ztf-cutouts
python score_pz4_ztf.py archive-ztf/ztf-most-2022.tbl ztf-cutouts orbit-inputs ztf.replay.json
```

OpenAI Codex assisted with archive retrieval, measurement, verification and drafting.
