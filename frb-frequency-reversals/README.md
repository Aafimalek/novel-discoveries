# Rising frequency pairs from FRB 20220912A

**Reproducible computation.** Of 90 multi-component bursts in a narrowband
subset of the second CHIME/FRB catalog, nine ended at a higher fitted
spectral peak than they began. All nine came from FRB 20220912A, which
contributed 34 events. The other 27 repeating sources contributed 56,
all falling. This is an exploratory catalog measurement.

Run `python replay.py ../frb-cache` from here with Python 3.13 and curl.
The command verifies the CHIME and Nancay input hashes and compares the
340-event table byte for byte. The narrowband cut requires both endpoint
spectral running values at most -100. We chose it after inspecting the data.
The grouping and endpoint fits are those of the CHIME/FRB Collaboration
([catalog](https://doi.org/10.11570/25.0066)). The Nancay comparison uses
[Hewitt et al.](https://doi.org/10.5281/zenodo.13889738).

OpenAI Codex performed the literature search, analysis, coding and writing
at Aafi Khan Malek's direction.
