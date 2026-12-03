# Can the Vida gauge stand in for Leaburg summer water temperatures?

**Status: reproducible computation.** The published transfer equation estimated June–September daily mean temperatures below Leaburg Dam within **0.241 °C mean absolute error** across 609 paired days in 2021–2025. Directly substituting upstream Vida readings gave **0.984 °C** error, with the upstream gauge cooler on every paired day in these summers. A new linear fit trained through 2020 produced almost the same error as the published equation.

## Question and data

Weedop et al. used paired gauge data to estimate water temperature below Leaburg Dam before 2017, when downstream temperature monitoring began. Their published equation gives Leaburg temperature as `1.14 × Vida − 0.75 °C`. We applied the equation unchanged to five June–September seasons after the paper's analysis period ended in 2020. This asks how the transfer held up on later measurements. The response is the daily mean at USGS station 14163150. The input is the same date's daily mean at USGS station 14162500. [Weedop et al. (2026)](https://doi.org/10.1093/tafafs/vnag008) · [Vida gauge](https://waterdata.usgs.gov/monitoring-location/USGS-14162500/) · [Leaburg gauge](https://waterdata.usgs.gov/monitoring-location/USGS-14163150/)

The frozen daily-values download spans January 2017–December 2025 and uses parameter 00010 and statistic 00003. We included finite observations marked exactly `A` in the daily-values table. The second USGS API agreed on the values of all 6,305 approved site-days, including 15 that carry the extra `A:[4]` code in the older format. Those 15 days were excluded under the primary rule and all fall outside the holdout summer months. All five later summers contributed 122 days except 2023, which contributed 121. The refit has an intercept and a slope estimated by least squares on 1,234 paired daily means in 2017–2020, including the other seasons. [USGS daily-values data](https://waterservices.usgs.gov/nwis/dv/?format=rdb&sites=14162500,14163150&parameterCd=00010&statCd=00003&startDT=2017-01-01&endDT=2025-12-31&siteStatus=all) · [USGS daily OGC collection](https://api.waterdata.usgs.gov/ogcapi/v0/collections/daily)

## Later summer results

| Prediction | June–September mean absolute error (°C) | Mean bias (°C) | July–August mean absolute error (°C) |
| --- | ---: | ---: | ---: |
| Published equation | 0.241 | +0.072 | 0.245 |
| New fit through 2020 | 0.244 | +0.093 | 0.245 |
| Vida gauge directly | 0.984 | −0.984 | 1.165 |

The published equation reduced mean absolute error by **75.5%** compared with using the upstream readings directly. Its annual error ranged from **0.161 °C** in 2022 to **0.353 °C** in 2023. At an illustrative 16 °C threshold, Leaburg reached 16 °C on 55 days. The equation identified 47 of those days, missed eight, and flagged 12 additional days. Vida measurements alone identified zero of the 55 days. Neither 18 °C nor 20 °C occurred at Leaburg in the held-out daily means. Those thresholds contribute no evidence on extreme-temperature detection. [Full per-year scores and threshold counts](results.json)

This is a retrospective test of one gauge pair and a contemporaneous upstream input. It supports estimating downstream daily means at this site under the observed conditions. The yearly spread describes the five sampled summers. Historical accuracy before downstream monitoring, future extremes, changes after dam removal, and fish responses require different evidence.

## Verification

Run with CPython 3.13.17 from this directory. The checker independently parses the raw USGS rows, uses decimal arithmetic to recompute model scores and compares both pinned USGS inputs. The OGC CSV is a normalized snapshot of approved rows, with dates and values retained. The archived USGS daily values and replay code are included.

```sh
python analyze.py usgs-daily-means.rdb results.replay.json
python verify_results.py --replay results.replay.json
```

To cross-check the second data route against the live archive, save the [matching USGS OGC request](https://api.waterdata.usgs.gov/ogcapi/v0/collections/daily/items?f=json&monitoring_location_id=USGS-14162500%2CUSGS-14163150&parameter_code=00010&statistic_id=00003&time=2017-01-01T00%3A00%3A00Z%2F2025-12-31T23%3A59%3A59Z&limit=10000) as `usgs-ogc.json` and pass `--ogc usgs-ogc.json` to the verifier. The two responses were retrieved on 3 December 2026.

OpenAI Codex assisted with retrieval, computation, verification and drafting under Aafimalek's direction.
