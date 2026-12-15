# Wolf 1455 research preprint

[Read the PDF](wolf-1455.pdf) · [Edit the LaTeX source](wolf-1455.tex) | [Zenodo metadata](zenodo.md)

Version 1.0 uses a dated preprint header in place of the AASTeX submission banner. The analysis and data link points to the exact research revision used in the paper. The source is self-contained apart from its TeX dependencies.

Build from this directory with AASTeX 7.0.1, booktabs, TikZ and microtype. Run three times to settle the citations and references.

```sh
pdflatex -interaction=nonstopmode -halt-on-error wolf-1455.tex
```

The archived build used MiKTeX 25.12, pdfTeX 4.23, SOURCE_DATE_EPOCH=1797292800 and FORCE_SOURCE_DATE=1 with an external output directory. The figures are embedded as TikZ. Figure 1 values come from the velocity comparisons in spectra.txt and velocity_audit.txt. Table 1 uses mass_test.txt. Table 2 uses disentangle.txt. Figure 2 uses the BP minus RP color and absolute G from data/control.csv and data/dr4-source.csv. See [the separation analysis](../SEPARATION.md) for the color, template and binding tests. Follow the [analysis instructions](../README.md) to reproduce the underlying results. Original text and figures are under CC BY 4.0. Survey products retain their source terms.
