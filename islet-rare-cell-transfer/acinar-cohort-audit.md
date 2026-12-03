# Full-cohort check of acinar label transfer

**Status.** Reproducible computation against published mouse islet atlas labels.

The initial study-level screen estimated 34.2% acinar precision in the held-out `8-16wNOD` cohort. That estimate depended on five sampled false positives. A replay of the original weighted confusion matrix showed that two samples supplied about 88% of its estimated false positives. The sample-level follow-up rescored all **53,690 eligible cells** in that cohort using the same logistic model, feature panel, and 12,779 training cells from the other studies. The 2,337 originally sampled test cells reproduced the earlier weighted confusion matrix exactly.

| Full held-out cohort | Count |
| --- | ---: |
| Reference acinar labels | 65 |
| Acinar calls | 147 |
| Matching acinar labels | 64 |
| Extra acinar calls | 83 |
| Acinar precision | 43.5% |
| Acinar recall | 98.5% |

The 83 atlas-discordant calls included 19 alpha, 18 ductal, and 18 stellate cells. Of the 83, 72 occurred in the cohort’s three 16-week libraries, and 39 came from SRR7610301. The full-cohort count reduces the apparent importance of SRR7610300 from the weighted screen. The 18 called ductal cells and 18 called stellate cells had stronger acinar marker signals and weaker corresponding lineage marker signals than other cells of the same atlas label in those same libraries. These comparisons are descriptive and partly reflect what the classifier recognizes.

This identifies a cohort-specific failure mode in acinar label transfer. It does not settle cell identity or establish an RNA contamination, doublet, or age effect. The independent Tabula Muris cohort from the first report showed 94.2% acinar precision, using that study’s own annotations. A data note could describe the census and annotation sensitivity. A broader methods paper would need a prespecified replication with additional libraries and a way to distinguish mechanisms. [Mouse islet atlas](https://www.nature.com/articles/s42255-023-00876-x) · [Tabula Muris](https://escholarship.org/uc/item/4g6228b7)

## Replay

Use the Python and atlas versions in the project README. The scripts use the earlier results JSON as the baseline and the same atlas asset as the initial analysis. The atlas SHA-256 is `e7a080698bfbd7a7ddfd01d4e400c1fbd7da4b022a731e38a5bd0e25055cf7ad`.

```powershell
$env:OPENBLAS_NUM_THREADS = '2'
$env:OMP_NUM_THREADS = '2'
python islet_acinar_error_audit.py mouse-islets.h5ad islet-cross-study-results.json islet-acinar-error-replay.json
python islet_acinar_full_holdout.py mouse-islets.h5ad islet-cross-study-results.json islet-acinar-full-holdout-replay.json
```

Verification ended with `NOD acinar 64/65 recall, 64/147 precision`. The snapshots retain confusion counts, sample-level metrics, and descriptive marker comparisons.

OpenAI Codex wrote and ran the analysis, checked the outputs, and drafted this note.
