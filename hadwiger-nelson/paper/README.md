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

Build the paper with Tectonic `0.17.0+20260731`.

```sh
SOURCE_DATE_EPOCH=1796083200 tectonic g510-lean-verification.tex
sha256sum -c SHA256SUMS
```
