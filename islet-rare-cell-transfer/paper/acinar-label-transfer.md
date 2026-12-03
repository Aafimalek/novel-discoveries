# Acinar label transfer across three mouse pancreatic cohorts

**Status.** Reproducible analysis of agreement with released single-cell annotations.

## Abstract

A model trained on the mouse pancreatic islet atlas recovered more than 98% of annotated acinar cells in three evaluations, while precision varied from 43.5% to 94.2%. In a new external evaluation on 3,610 cells from the Mouse Cell Atlas (MCA), 211 of the 220 extra acinar calls carried original erythroblast annotations. The comparable failure in the held-out non-obese diabetic (NOD) islet study involved several different lineages. The results separate the ability to recover an annotated acinar signal from the reliability of an acinar call in a new cell mixture.

## Data and comparison

The integrated islet atlas supplies the reference training counts. The `8-16wNOD` result is a whole-study holdout. Its full-cohort run classified all 53,690 cells with supported reference labels. The independent Tabula Muris FACS pancreas cohort covers four mice. The new adult MCA pancreas cohort is accession GSM2906458 and uses Microwell-seq. A deterministic full barcode join with the original Figshare cell assignments retained 3,610 of 4,405 cells, including 260 annotated acinar cells. Cells without matched assignments were excluded. All matched original labels were kept for the binary acinar evaluation, including labels outside the classifier's output taxonomy. [Mouse islet atlas](https://www.nature.com/articles/s42255-023-00876-x) · [Tabula Muris](https://escholarship.org/uc/item/4g6228b7) · [MCA count matrix](https://www.ncbi.nlm.nih.gov/geo/query/acc.cgi?acc=GSM2906458) · [MCA versioned annotation release](https://doi.org/10.6084/m9.figshare.5435866.v8)

For the MCA test, the atlas training subset comprised 15,116 cells drawn using the original deterministic script. The 700 training features were selected within 15,753 unique shared gene names. Library totals were computed before subsetting genes. The model used library-size normalization, log transformation, row normalization, and class-balanced logistic regression. A cosine centroid classifier was run on the same feature panel. The external cohorts used their own shared-gene intersections.

## Results

| Evaluation, logistic model | Annotated acinar / total | Correct acinar calls / all acinar calls | Recall | Precision | False-positive rate among annotated non-acinar |
| --- | ---: | ---: | ---: | ---: | ---: |
| Held-out NOD islet cohort | 65 / 53,690 | 64 / 147 | 98.5% | 43.5% | 0.155% |
| Tabula Muris FACS pancreas | 182 / 1,564 | 179 / 190 | 98.4% | 94.2% | 0.796% |
| Mouse Cell Atlas pancreas | 260 / 3,610 | 258 / 478 | 99.2% | 54.0% | 6.57% |
| MCA, excluding reference erythroblasts | 260 / 2,793 | 258 / 267 | 99.2% | 96.6% | 0.355% |

Both MCA models recovered 258 of the 260 reference acinar cells. The logistic classifier made 220 extra acinar calls and the centroid made 108, giving 54.0% and 70.5% precision respectively. The original erythroblast annotations account for 211 logistic errors and 100 centroid errors. The source atlas output taxonomy has no separate erythroblast class. Removing the 817 MCA cells already identified as erythroblasts by the external annotations reduces the logistic model's extra calls from 220 to nine. This is an analysis of the annotated cell mixture. It does not test deployment on cells with unknown identities.

The very low acinar prevalence in the held-out NOD cohort explains why a low false-positive rate can coexist with low precision. In MCA the false-positive rate is much higher, with errors concentrated in a particular reference population. The results describe agreement with published annotations. They do not establish the cause of the erythroblast calls or biological identities of discordant cells. The independently annotated MCA comparison comes from one archived pancreas sample and differs in tissue preparation and platform from the islet cohort.

## Follow-up using a fixed erythroid marker rule

We tested whether a simple expression rule could flag acinar calls for manual review without access to the reference answers. We used five published erythroid markers, `Alas2`, `Gypa`, `Slc4a1`, `Epb42`, `Klf1`. The rule withheld an acinar call if at least two distinct markers had recorded expression. The panel and threshold were fixed before running the rule. The earlier error analysis motivated the test in MCA, so this is a retrospective check. The Tabula Muris count matrix did not contain `Epb42`. We kept the two-marker threshold on the four available markers there. [Erythroid marker study](https://doi.org/10.1073/pnas.1401598111)

The rule flagged **13 of 817** reference erythroblasts in MCA. It caught **2 of the 211** erythroblasts that had been assigned acinar. Of the 220 total extra acinar calls, **218** remained. The number of correct calls went from 258 to 258. This explains why the precision after ideal reference-label exclusion cannot be obtained by this simple rule. The independent Tabula Muris comparison went from 179 correct and 11 extra calls to 179 correct and 11 extra calls.

## Follow-up with an erythrocyte training class

This exploratory comparison added 91 original erythrocyte annotations from the Tabula Muris FACS aorta release, representing six mice. Per target, the base and expanded models used the same 700 features selected on the islet training sample from genes shared by the three assays. This extra gene-matching requirement changed the MCA baseline from 220 to 213 extra calls, so the class-expansion analysis uses its own matched baseline.

| Cohort | Correct calls, baseline to expanded | Extra calls, baseline to expanded | Precision, baseline to expanded |
| --- | ---: | ---: | ---: |
| Mouse Cell Atlas pancreas | 258 to 258 | 213 to 135 | 54.8% to 65.6% |
| Tabula Muris FACS pancreas | 179 to 179 | 11 to 9 | 94.2% to 95.2% |

The MCA extra calls from reference erythroblasts fell from 203 to 127. An originally correct acinar prediction switched to erythrocyte even though the total number of correct acinar predictions held steady. The erythrocyte label also captured cells with several other reference labels. The findings concern acinar precision in these samples. In Tabula Muris, all four pancreas donors also provided aorta training cells. MCA is an independent study and was used to identify the original confusion before this intervention.

## Replay

Use Python 3.13.17, NumPy 2.5.5, SciPy 1.18.1, and h5py 3.16.0. The project README describes the large training atlas download and original Tabula Muris replay. This analysis downloads the primary MCA author assignments and the primary count matrix directly. Hashes for both downloads and the pinned training atlas are in `islet-mca-results.json`.

```powershell
$env:OPENBLAS_NUM_THREADS = '2'
$env:OMP_NUM_THREADS = '2'
curl.exe -fLSs https://ftp.ncbi.nlm.nih.gov/geo/samples/GSM2906nnn/GSM2906458/suppl/GSM2906458_Pancreas_dge.txt.gz -o GSM2906458_Pancreas_dge.txt.gz
curl.exe -fLSs https://ndownloader.figshare.com/files/11083451 -o MCA_CellAssignments.csv
python islet_mca_replication.py mouse-islets.h5ad islet-cross-study-results.json GSM2906458_Pancreas_dge.txt.gz MCA_CellAssignments.csv islet-mca-results.json
python compare_islet_cohorts.py islet-acinar-full-holdout.json islet-tabula-muris-results.json islet-mca-results.json --output acinar-cohort-comparison.json
python islet_marker_abstention.py mouse-islets.h5ad GSM2906458_Pancreas_dge.txt.gz MCA_CellAssignments.csv tabula-pancreas-member.bin tabula-muris-annotations.csv erythroid-abstention-results.json
python verify_marker_abstention.py erythroid-abstention-results.json
curl.exe -fLSs --range 559-3542450 https://ndownloader.figshare.com/files/10700143 -o aorta-tabula-member.bin
python islet_expand_erythroid_class.py mouse-islets.h5ad GSM2906458_Pancreas_dge.txt.gz MCA_CellAssignments.csv tabula-pancreas-member.bin aorta-tabula-member.bin tabula-muris-annotations.csv expanded-erythroid-results.json
python paper/build_acinar_results.py --check
```

The verifier prints `Verified 64/147 NOD, 179/190 Tabula Muris, and 258/478 MCA acinar precision counts` and `Verified 211/220 MCA logistic false positives had reference erythroblast labels`.

OpenAI Codex acquired the data, implemented and ran the analyses, verified the results and drafted the note.

## Older-mouse validation of the added class

We reused the same class-expansion comparison in the author-released Tabula Muris Senis pancreas data. Both fits used the same islet-derived features within each assay. The droplet cohort contains 6,201 cells from eight older mice. The FACS cohort contains 1,796 cells from four older mice after excluding 1,588 cells from three-month-old mice, whose four donor IDs overlap the aorta training data. The retained mice were 18–30 months old and donor-disjoint from the aorta training set. Neither assay provided a separate erythroid reference label. This checks acinar performance on an additional cell mixture. [Tabula Muris Senis paper](https://doi.org/10.1038/s41586-020-2496-1) · [Versioned pancreas files](https://figshare.com/articles/dataset/Tabula_Muris_Senis_Data_Objects/12654728/1)

| Assay | Correct / reference, baseline to expanded | Extra calls, baseline to expanded | Precision, baseline to expanded |
| --- | ---: | ---: | ---: |
| Droplet | 2,141 / 2,141 in both fits | 184 to 185 | 92.09% to 92.05% |
| FACS | 376 / 385 to 365 / 385 | 12 to 9 | 96.91% to 97.59% |

In the Senis FACS set, eleven previously correct acinar cells moved into the erythrocyte class. The total number of correct acinar calls fell by eleven. The improvement on Mouse Cell Atlas therefore has a sensitivity cost in this older FACS cohort. In Senis droplet, neither precision nor recall changed substantially. The [recorded comparison](../senis-acinar-results.json) includes cohort counts, predicted/reference counts, and input hashes.

Use the same Python environment and training inputs as above. The versioned Figshare files have MD5 values `c6fba1219fadd833f9d7c1c6ac231eeb` for droplet and `139fd8921ded17ba66a3c53ce6b98333` for FACS.

```powershell
curl.exe -fLSs https://ndownloader.figshare.com/files/23872580 -o senis-droplet-pancreas.h5ad
curl.exe -fLSs https://ndownloader.figshare.com/files/23872643 -o senis-facs-pancreas.h5ad
python islet_senis_check.py mouse-islets.h5ad aorta-tabula-member.bin tabula-muris-annotations.csv senis-droplet-pancreas.h5ad senis-facs-pancreas.h5ad senis-acinar-results.json
python verify_senis_check.py
```

## Matched comparison with a narrower erythroid safeguard and a cosine centroid

A targeted rule kept the baseline atlas predictions and withheld only a baseline acinar call whose normalized expression was closer to the aorta erythrocyte mean than to the atlas acinar mean. We also required the score to exceed the 99th percentile of atlas acinar margins computed by holding out each acinar cell's study from the acinar centroid. The original feature panel selection used all source training studies. Evaluation labels from the four external cohorts played no role in choosing the rule. The cutoff was zero in all four tests, and the rule withheld no acinar calls.

A second comparison classified cells by cosine similarity to the original atlas class centroids, without adding the erythrocyte class. Within each row below, all models used the same 700 training-selected features from the genes shared by the atlas, aorta and evaluation assay.

| Cohort | Atlas logistic correct / called | Expanded logistic correct / called | Atlas centroid correct / called | Reference acinar |
| --- | ---: | ---: | ---: | ---: |
| Mouse Cell Atlas | 258 / 471 | 258 / 393 | 258 / 404 | 260 |
| Tabula Muris | 179 / 190 | 179 / 188 | 179 / 195 | 182 |
| Senis droplet | 2,141 / 2,325 | 2,141 / 2,326 | 2,141 / 2,343 | 2,141 |
| Senis FACS | 376 / 388 | 365 / 374 | 377 / 395 | 385 |

In MCA the matched-panel centroid had 63.9% precision compared with 65.6% for expanded logistic. The previously reported centroid precision of 70.5% came from the broader 15,753-gene intersection, before the restriction to the 13,442 genes also present in the aorta data. Both analyses selected 700 features from their eligible genes. In Senis FACS, centroid recovered 12 more true acinar calls and made nine more extra calls than expanded logistic. The baseline logistic fit recovered one fewer true cell than centroid and made six fewer extra calls. Model choice depends on the assay and the cost of extra versus missed calls. These retrospective tests still include one Mouse Cell Atlas pancreas sample.

The supplementary scripts use the downloads described above and save the source file hashes alongside each result. From the project root:

```powershell
$files = @('mouse-islets.h5ad','GSM2906458_Pancreas_dge.txt.gz','MCA_CellAssignments.csv','tabula-pancreas-member.bin','aorta-tabula-member.bin','tabula-muris-annotations.csv','senis-droplet-pancreas.h5ad','senis-facs-pancreas.h5ad')
python islet_acinar_targeted_veto.py @files targeted-veto-results.json
python islet_acinar_centroid_fallback.py @files centroid-four-cohorts-results.json
python verify_islet_targeted_veto.py
```

## Donor and prevalence checks

Replaying both Senis classifiers with counts grouped by mouse shows that the entire net FACS loss of 11 correct acinar calls was concentrated in one 24-month donor. That mouse went from 107 to 96 correct calls among its 110 annotated acinar cells. The other three donors had unchanged correct-call counts. Both droplet fits retained all 2,141 correct calls. These are sample-specific outcomes.

| Cohort | Baseline logistic | Expanded logistic | Cosine centroid |
| --- | ---: | ---: | ---: |
| Mouse Cell Atlas | 13.6% | 19.9% | 18.7% |
| Tabula Muris | 55.5% | 60.4% | 46.2% |
| Senis droplet | 18.2% | 18.1% | 16.9% |
| Senis FACS | 53.7% | 60.0% | 43.7% |

These are standardized precisions at 1% reference prevalence, holding each measured sensitivity and false-positive rate fixed within its cohort. The ranking at any common prevalence strictly between zero and one follows by cross-multiplying the precision expressions. With sensitivity t and false-positive rate f, precision is p t / (p t + (1 − p) f), so the sign of A minus B is the sign of t_A f_B − t_B f_A. This removes the dependence on common reference prevalence. It leaves cohort-specific expression, negative-class composition and assay effects in the measured rates. The expanded FACS model improves precision at common prevalence and sacrifices sensitivity.

```powershell
python islet_senis_check.py mouse-islets.h5ad aorta-tabula-member.bin tabula-muris-annotations.csv senis-droplet-pancreas.h5ad senis-facs-pancreas.h5ad senis-donor.replay.json --by-donor
python standardize_acinar_prevalence.py targeted-veto-results.json centroid-four-cohorts-results.json standardized-prevalence.replay.json
python verify_prevalence_and_donors.py
python paper/build_acinar_results.py --check
```

Individual-cell transitions were replayed across the same older donors. The 11 FACS acinar cells lost from the correct class all changed to erythrocyte and all came from mouse `24_60_M`. No previously missed acinar cell was recovered. The same mouse had four endothelial cells stop receiving the acinar label. A second mouse gained one false acinar call with a leukocyte reference label. The droplet models agreed on every annotated acinar cell, and differed by one extra call with a ductal reference label. The paired changes are in [the recorded results](../senis-paired-calls.json).

```sh
python islet_senis_check.py mouse-islets.h5ad aorta-tabula-member.bin tabula-muris-annotations.csv senis-droplet-pancreas.h5ad senis-facs-pancreas.h5ad senis-paired.replay.json --by-donor --paired-calls
python verify_prevalence_and_donors.py
```
