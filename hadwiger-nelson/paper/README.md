# A Lean verification of Heule's 510-vertex unit-distance graph

[Preprint](g510-lean-verification.pdf) · [LaTeX](g510-lean-verification.tex) ·
[Lean and exact replay](../verification/g510-lean/verification-note.md)

Lean verifies a proper five-colouring and excludes every proper
four-colouring of the pinned finite graph. The theorem is
`HN.G510.chromatic_five_witness`. A separate Lean theorem checks the
real unit-distance identity for every listed edge. The checked theorem
`HN.G510.unit_distance_plane_requires_five` rules out a proper four-colouring
of the real plane. The logged strict build passed once, and a fresh
repeat hit the memory cap.

An earlier Lean proof by Nesterov
([vasnesterov/HadwigerNelson](https://github.com/vasnesterov/HadwigerNelson))
also shows that the plane is not four-colourable using this graph. Its
SAT step relies on `Lean.ofReduceBool`. Here the refutation is replayed
in the kernel with only `propext`, `Classical.choice` and `Quot.sound`.

The note is AI-authored. ChatGPT and OpenAI Codex built the Lean
development and wrote the note. Aafi Khan Malek directed the project and
checked the results. Claude (Anthropic) made the 2 December 2026
revisions.

The 2 December 2026 revision was built with MiKTeX pdfTeX 4.23
(MiKTeX 25.12). The output is reproducible only with the same TeX
distribution. Version 1 was built with Tectonic `0.17.0+20260731`.

```sh
export SOURCE_DATE_EPOCH=1796169600 FORCE_SOURCE_DATE=1
pdflatex g510-lean-verification.tex
pdflatex g510-lean-verification.tex
sha256sum -c SHA256SUMS
```
