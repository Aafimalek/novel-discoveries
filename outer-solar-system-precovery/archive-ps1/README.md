# Independent Pan-STARRS single-exposure check

**Status.** Reproducible fixed-position measurement. No persuasive detection.

We retrieved all 52 Pan-STARRS warp cutouts in the earlier CADC search and tested both saved orbits, one from the 2023–2025 catalog alone and one also using the three 2019 DECam candidates. Neither orbit includes these Pan-STARRS measurements. The detector images span 2012–2014. FITS exposure starts are in TAI, so we added half the exposure time and converted to UTC for the F51 topocentric predictions. Duplicate skycells of the same exposure count once. A tile with larger control coverage is preferred where both cover the fixed prediction.

For each fixed prediction, we measured point-source amplitude with a Gaussian template and constant background. We evaluated three profile widths, 1.0, 1.3 and 1.6 arcseconds, and used shifted copies of the entire track as local controls. Each exposure was normalized to the robust control spread, and each night was weighted equally. The saved results contain mean and median night scores, all filters and a separate g/r/i comparison, and the controls behind every rank.

At the 1.3″ width using all filters, both tracks supported usable measurements in 20 distinct exposures. The catalog-only mean ranked behind or tied 19 of 60 controls across 10 nights. The 2019-assisted mean ranked behind or tied 61 of 79 controls across nine nights. Median aggregation for the latter ranked behind or tied eight of 79 controls. Some stamps have incomplete coverage or strong background structure. No coherent signal recurred across the profile widths and aggregation choices. We did not calibrate the limiting magnitude of these individual warps, so the result does not establish an exclusion limit or rule out the archived DECam candidates. [Pan-STARRS warp documentation](https://outerspace.stsci.edu/spaces/PANSTARRS/pages/298812337/PS1%2BWarp%2BImages) · [Pan-STARRS timing convention](https://outerspace.stsci.edu/spaces/PANSTARRS/pages/298812205/PS1%2BFAQ%2B-%2BFrequently%2Basked%2Bquestions) · [MPC observatory codes](https://docs.minorplanetcenter.net/mpc-ops-docs/apis/obscodes/)

## Replay

Run from the parent project directory using the pinned orbit dependencies. The fetcher removes the cutout server's file-creation timestamp and retains the full science header and pixel arrays. Compare the resulting manifest to the pinned SHA-256 entries before running the analysis.

```sh
python fetch_pz4_ps1_warps.py archive-2019/cadc-2012-09-12-2015-12-31.tsv ps1-inputs
python fetch_pz4_replay_inputs.py orbit-inputs
python score_pz4_ps1_warps.py mpc-2023-PZ4.json archive-2019/decam-2019-orbit-crosscheck.json ps1-inputs/ps1-warp-manifest.json orbit-inputs ps1-inputs ps1-track.replay.json
python verify_pz4_ps1_warps.py
```

OpenAI Codex collected and checked the archived cutouts, ran the measurements and wrote the report.
