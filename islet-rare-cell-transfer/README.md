# Rare cell-type label recovery in the mouse pancreatic islet atlas

**Status.** Reproducible computational pilot. The study tests recovery of published labels from expression. The source authors created the reference labels using an integrated atlas, so the intra-atlas comparisons measure agreement with their annotation scheme.

## Cohort

The versioned atlas contains 301,796 cells, nine source studies and 56 experimental samples. The analysis excludes 48,631 cells carrying one of three generic labels, “unknown”, “cell”, or “pancreatic endocrine cell”. Among the remaining 253,165 cells, exactly two assigned types fall below 1% prevalence.

| Atlas type | Cells | Source studies containing the type | Eligible study holdouts |
| --- | ---: | ---: | ---: |
| Schwann cell | 617 | 9 | 7 |
| Pancreatic acinar cell | 480 | 6 | 4 |

A rare-label holdout needs at least 20 reference-labeled cells from at least two experimental samples, with at least 50 reference-labeled cells and two studies on the training side. “Sample” follows the atlas and can represent pooled animals. The atlas paper already reported 617 Schwann cells. In the original harmonized annotations for those cells, 461 had no label, 90 were labeled stellate, 56 endothelial, and ten carried other labels. For acinar cells, 218 were labeled acinar, 38 mixed acinar/ductal, 218 unlabeled, and six other. These are annotation provenance counts. [Atlas paper](https://www.nature.com/articles/s42255-023-00876-x) · [Versioned data collection](https://cellxgene.cziscience.com/collections/296237e2-393d-4e31-b590-b03f74ac5070)

## Method

The Open Problems S3 endpoint returned HTTP 403. This pilot instead uses the authors' versioned CELLxGENE asset, which has the original `raw/X` integer counts and explicit study and sample fields. It defines its own whole-study splits and metrics. The original benchmark remains a provenance reference. [Open Problems atlas](https://openproblems.bio/datasets/cellxgene_census-mouse_pancreas_atlas/) · [Benchmark definition](https://openproblems.bio/benchmarks/label_projection/?version=v2.0.0)

The fixed seed samples at most 256 cells per study and label. The model holds out each complete study, including all its samples. Training-only feature scoring picks 700 expression features. Both the class-balanced logistic model and the cosine nearest-centroid comparator use library-size normalization, log transformation, and row normalization. Inverse selection weights restore estimated within-study class frequencies for confusion matrices. The labels missing adequate training support are tracked. Fold metrics describe this defined subset.

The independently annotated Baron et al. mouse samples use inDrop. They were held outside model development. They contain six original Schwann annotations across two samples and zero original acinar annotations. Harmonization merges the two stellate subtypes, the immune subtypes, and the endocrine synonyms to atlas labels. Both models use a panel selected from main-atlas training expression among shared unique gene symbols. [Baron et al. study](https://pmc.ncbi.nlm.nih.gov/articles/PMC5228327/) · [GEO GSE84133](https://www.ncbi.nlm.nih.gov/geo/query/acc.cgi?acc=GSE84133)

## Held-out results

The nine fits used 15,116 selected cells. The table gives study-level medians and ranges across the eligible test folds. Precision is the fraction of predicted cells with the specified reference label. Recall is the fraction of cells with the reference label that the model recovered.

| Label | Eligible studies | Balanced logistic recall | Balanced logistic precision | Centroid recall | Centroid precision |
| --- | ---: | ---: | ---: | ---: | ---: |
| Schwann | 7 | 94.2% (70.5–100%) | 100% (67.5–100%) | 91.1% (20.0–100%) | 100% (72.0–100%) |
| Acinar | 4 | 100% (98.5–100%) | 93.5% (34.2–100%) | 98.6% (97.4–100%) | 93.3% (30.3–100%) |

The main **Schwann** weakness was in the held-out `chem` study, where balanced logistic recall was 70.5% and precision was 67.5%. Stellate was the most frequent wrong destination there. The centroid also fell to 20% recall in `5wNOD`, where the logistic estimate was 90%. In the independently annotated Baron samples, the logistic model called all six Schwann cells and made six Schwann calls in total. The centroid recovered five of six and made five calls. The comparison used 13,544 shared unique gene symbols. These six cells give a small cross-platform check.

The main **acinar** weakness was low precision in `8-16wNOD` despite 64 of 65 reference-positive acinar cells recovered. Balanced logistic precision was 34.2% and centroid precision was 30.3%. The largest sources of the weighted extra acinar calls in the logistic model were atlas-labeled stellate and ductal cells. The same two source classes also accounted for most extra acinar calls in `db/db`. In this retrospective evaluation, cellular abundance and annotation ambiguity matter even when the rare population is readily recovered.

## External acinar check

The independent Tabula Muris FACS pancreas cohort contained 1,564 annotated cells from four mice. The original annotations included 182 acinar cells. The release pairs matched with 17,629 unique gene symbols, and the pancreas count-table integrity check matched the ZIP member's expected CRC-32. [Tabula Muris study](https://escholarship.org/uc/item/4g6228b7) · [Pinned data release](https://doi.org/10.6084/m9.figshare.5829687.v7)

| Model | Acinar cells recovered | Acinar calls | Pooled recall | Pooled precision | Precision range across four mice |
| --- | ---: | ---: | ---: | ---: | ---: |
| Balanced logistic | 179/182 | 190 | 98.4% | 94.2% | 87.5–100% |
| Cosine centroid | 179/182 | 195 | 98.4% | 91.8% | 83.3–97.0% |

The external result supports transfer of the acinar signal. The low precision in the atlas's `8-16wNOD` fold appears cohort-specific in these data. A follow-up can compare original annotations, sample preparation and RNA contamination across that cohort and other datasets. The published atlas and external datasets use different annotation workflows, so the observed discrepancies alone establish neither the cause nor which annotation is biologically correct.

## Replay and limitations

The independent score audit recomputed each reported in-atlas recall, precision and F1 entry from the confusion matrices and checked the full input's SHA-256. The JSON outputs retain each fold and each external sample, all held-out label exclusions, the support counts and hashes. Use Python 3.13.17 with numpy 2.5.5, scipy 1.18.1, h5py 3.16.0 and requests 2.34.2. The atlas download is 4.07 GB. The raw archive and reference tables remain at their public sources.

Save each public input under the indicated filename. One call retrieves only the needed Tabula Muris ZIP member.

```powershell
$env:OPENBLAS_NUM_THREADS = '2'
$env:OMP_NUM_THREADS = '2'
python cellxgene_asset.py mouse-islets.h5ad
curl.exe -fLSs https://ftp.ncbi.nlm.nih.gov/geo/samples/GSM2230nnn/GSM2230761/suppl/GSM2230761_mouse1_umifm_counts.csv.gz -o GSM2230761_mouse1_umifm_counts.csv.gz
curl.exe -fLSs https://ftp.ncbi.nlm.nih.gov/geo/samples/GSM2230nnn/GSM2230762/suppl/GSM2230762_mouse2_umifm_counts.csv.gz -o GSM2230762_mouse2_umifm_counts.csv.gz
curl.exe -fLSs --range 237759012-251643164 https://ndownloader.figshare.com/files/10700143 -o tabula-pancreas-member.bin
curl.exe -fLSs https://ndownloader.figshare.com/files/10881908 -o tabula-muris-annotations.csv
python islet_study_support.py islet-study-support-replay.json --h5ad mouse-islets.h5ad
python islet_heldout_expression.py mouse-islets.h5ad islet-study-support-replay.json islet-cross-study-replay.json --baron GSM2230761_mouse1_umifm_counts.csv.gz GSM2230762_mouse2_umifm_counts.csv.gz
python islet_tabula_muris_check.py mouse-islets.h5ad islet-cross-study-replay.json tabula-pancreas-member.bin tabula-muris-annotations.csv islet-tabula-muris-replay.json
```

The atlas labels are retrospective annotations and may share cues across studies because they were produced during integration. The raw-count classifier held out whole studies and kept their labels out of feature selection and fitting. Precision estimates apply to the named-label cohort with the stated sampling and weighting. The external evaluations use study-specific gene intersections and merge published labels into the reference taxonomy. They provide focused out-of-atlas checks on two sequencing platforms, with small sample counts. A paper about causes of acinar misclassification would need preregistered tests on additional cohorts. Ambient RNA is one hypothesis worth testing with suitable original count data. A pancreatic study documents this issue in a separate dataset. [Related pancreatic acinar study](https://pmc.ncbi.nlm.nih.gov/articles/PMC13198085/)

OpenAI Codex collected the evidence, wrote and ran the audits, verified the results, and drafted this note.

See the [full-cohort acinar audit](acinar-cohort-audit.md) for the exact held-out precision and sample counts.

The [cross-cohort research note](paper/acinar-label-transfer.md) adds the independent Mouse Cell Atlas evaluation and compares the three cohorts.

## Short paper

[Cohort-dependent precision of acinar cell annotation in mouse pancreas (PDF)](paper/acinar-transfer.pdf) is the manuscript by Aafi Khan Malek. The [LaTeX source](paper/acinar-transfer.tex) draws its main table and follow-up results from [generated values](paper/acinar-results.tex). The [full research note](paper/acinar-label-transfer.md) retains the count-level analysis and input instructions.

The follow-up added an erythrocyte class with 91 training cells from Tabula Muris aorta. In the matched Mouse Cell Atlas evaluation, acinar precision increased from 54.8% to 65.6%, and correct calls remained at 258 out of 260. Extra calls fell from 213 to 135. Mouse Cell Atlas is an independent study, but we inspected it before designing the follow-up. The Tabula Muris pancreas comparison shares four donors with the added aorta training data.

From this directory, verify the manuscript values and compile the PDF with Tectonic (or run pdfLaTeX twice):

```powershell
python paper/build_acinar_results.py --check
Set-Location paper
tectonic acinar-transfer.tex
```

The [Tabula Muris Senis validation](paper/acinar-label-transfer.md#older-mouse-validation-of-the-added-class) found a cohort-specific trade-off. Adding the class kept all 2,141 acinar matches in the older droplet cohort and reduced the number of correct FACS acinar calls from 376 to 365.

A [matched classifier comparison](paper/acinar-label-transfer.md#matched-comparison-with-a-narrower-erythroid-safeguard-and-a-cosine-centroid) measures the precision–recall trade-off on the same features and records the outcome of a narrower safeguard.

The [donor and prevalence checks](paper/acinar-label-transfer.md#donor-and-prevalence-checks) quantify the older-mouse donor concentration and compare three matched classifiers at common prevalence.
