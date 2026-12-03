# Seven additional registered tiles around the 1 March 2017 flash

**Status: reproducible computation for the image search. The flash crater remains unconfirmed.** The expanded search uses two directed before/after pairs. The March 2012/2022 pair crosses the original central area. The May 2012/October 2023 pair has closely matched nominal lighting angles and covers a different strip. The flash location and search ranking come from the parent study. [NELIOTA flash catalog](https://doi.org/10.1051/0004-6361/201936709) · [October 2023 LROC image](https://data.lroc.im-ldi.com/lroc/view_lroc/LRO-L-LROC-3-CDR-V1.0/M1452749371LC)

| Pair | Nominal Sun incidence and azimuth differences | Tiles registered | Screened area (km²) | Passed brightness mask (km²) |
| --- | --- | ---: | ---: | ---: |
| March 2012 and March 2022, M185947993RC and M1402336478RC | 1.17°, 11.38° | 3 | 42.797 | 19.408 |
| May 2012 and October 2023, M193017601RC and M1452749371LC | 0.19°, 0.09° | 4 | 36.699 | 11.060 |

Areas refer to the registered pixels usable for each pair. The pairs can overlap previous searches and each other. All seven registered tiles use a 1.5 m grid. Across them, the median residual among image matches ranged from 1.24 to 1.35 grid pixels for the closely matched pair. Two endpoint tiles in the central pair failed registration. Two southern tiles in the 2012/2023 pair missed the approximate common footprint.

We examined the four strongest compact brightenings inside the brightness mask in each registered tile. The reviewed crops show terrain features already visible before the flash, including compact bright marks, bright rims and shadowed depressions. None establishes a newly formed crater. The screen covers the stated image pairs and masks. Small or low-contrast changes and terrain outside the screened pixels remain open.

| Pair | Compared crops |
| --- | --- |
| 2012/2022 | [5.6 km south](flash-center-rank11--5600.png), [center](flash-center-rank11-0.png), [5.6 km north](flash-center-rank11-5600.png) |
| 2012/2023 | [5.6 km south](flash-matched-rank17--5600.png), [center](flash-matched-rank17-0.png), [5.6 km north](flash-matched-rank17-5600.png), [11.2 km north](flash-matched-rank17-11200.png) |

## Replay

Run from the parent lunar project directory with its pinned dependencies. These commands use the calibrated PDS files and the frozen footprint ranking.

```sh
python fetch_inputs.py inputs inputs.json additional-outer-pair-inputs.json expanded-pair-review/new-inputs.json
for offset in -11200 -5600 0 5600 11200; do
  python search_matched_outer_pair.py inputs flash-region-pds-footprints.json flash-region-pair-ranking.json "center-${offset}.replay.json" --pair-rank 11 --north-offset-m "$offset" --screened-figure "center-${offset}.replay.png"
done
for offset in -16800 -11200 -5600 0 5600 11200; do
  python search_matched_outer_pair.py inputs flash-region-pds-footprints.json flash-region-pair-ranking.json "matched-${offset}.replay.json" --pair-rank 17 --north-offset-m "$offset" --screened-figure "matched-${offset}.replay.png"
done
python verify_results.py
```

OpenAI Codex assisted with archive retrieval, registration, visual inspection, verification and drafting.
