# A barrier for intertwined branches in the width-three project

This package contains two different results; neither solves the width-three
1/3–2/3 conjecture.

- **Actual posets (written proof):** `notes.md` gives necessary constraints on
  the low/high split of a hypothetical no-balanced good-pair branch partitioned
  into two chains. As an application, it gives a sufficient probability bound
  when the exclusive upset minus its root is a chain and one additional vertex.
  The precise good-pair and probability assumptions are in the note. These
  statements are not fully formalized here.
- **Synthetic histogram (Lean):** `LateHistogramBarrier.lean` verifies a
  four-component, antitone cutoff mixture for 3×4 arms, with root-first
  probability 7/43, no balanced pair, and a majority order in which a follows
  the first arm vertex. The theorem `marginal_does_not_force_conditioned_xyz`
  verifies all same-sided marginal XYZ inequalities and failure of a
  conditioned XYZ inequality for this explicit histogram.
  `check_marginal.py` independently checks the marginal inequalities
  for distinct labels with exact integers.

The Lean file imports only Init. Validation was with Lean 4.36.0, one worker,
and a 650 MB Lean memory cap. Run:

    lean -j1 -M650 -DwarningAsError=true LateHistogramBarrier.lean
    python3 check_marginal.py
    sha256sum -c SHA256SUMS

`marginal-lean.log` records the strict Lean replay. The audited theorems
use only `propext` and, where reported, `Quot.sound`.
`marginal.log` is the separate Python output. The package contains no
compiled files or solver outputs used as Lean proof oracles.
