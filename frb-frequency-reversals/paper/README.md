# AASTeX manuscript

[Read the PDF](frb-20220912a.pdf) · [Edit the LaTeX source](frb-20220912a.tex)

Build from this directory with AASTeX 7.0.1, booktabs, TikZ and microtype. Run three times to settle the citations and references.

```sh
pdflatex -interaction=nonstopmode -halt-on-error frb-20220912a.tex
```

The archived build used MiKTeX 25.12, pdfTeX 4.23, SOURCE_DATE_EPOCH=1797292800 and FORCE_SOURCE_DATE=1 with an external output directory. The figure is embedded as TikZ. Its values come from results/events.csv, sorted by descending absolute endpoint rate and rounded to four decimals for plotting. Follow the [analysis instructions](../README.md) to reproduce the underlying results. Original text and figures are under CC BY 4.0. Survey products retain their source terms.
