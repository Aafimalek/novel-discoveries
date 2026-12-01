#!/usr/bin/env python3
"""Case tree for the degree-one refutation.

usage: mktree.py TREE.json leaves        # print `TAG PINS` per leaf (path order)
       mktree.py TREE.json lean OUT.lean # emit DegOneMain.lean

A node is {"split": "g.a.d", "pos": node, "neg": node} or {"leaf": "TAG"}.  The
positive branch adds the unit `freq (g,a) ≥ d`, the negative branch its
negation; the pins of a leaf are its path, in order.  The Lean proof composes
`noModel_split` along the tree, so the case analysis is purely propositional.
"""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import degone  # noqa: E402


def lit(spec):
    return degone.parse_pins(spec)[0][0]


def leaves(node, path=()):
    if "leaf" in node:
        yield node["leaf"], ",".join(path)
        return
    s = node["split"]
    yield from leaves(node["pos"], path + (s,))
    yield from leaves(node["neg"], path + ("-" + s,))


def term(node, pins):
    P = "[" + ", ".join(f"[{x}]" for x in pins) + "]"
    if "leaf" in node:
        return f"{node['leaf']}Linked.noModel"
    l = lit(node["split"])
    return (f"noModel_split {P} ({l}) (by decide)\n    ({term(node['pos'], pins + [l])})\n"
            f"    ({term(node['neg'], pins + [-l])})")


def main():
    tree = json.loads(Path(sys.argv[1]).read_text())
    if sys.argv[2] == "leaves":
        for tag, pins in leaves(tree):
            print(tag, pins)
        return
    tags = [t for t, _ in leaves(tree)]
    imports = "".join(f"import {t}Linked\n" for t in tags)
    src = f"""{imports}
/-!
# Size 17 has no label of frequency one

`noModel_root` composes the refuted leaves of the case tree `{Path(sys.argv[1]).name}`
with `noModel_split`; `no_freq_one` combines it with the geometry: every
linear saturated `Design 6` of size 17 with a frequency-one label yields a
model of `degOneCNF []`.
-/

namespace LatinGap.PairEncoding.DegreeOne
open LatinGap LatinGap.PairEncoding

theorem noModel_root : ¬ ∃ v : ℕ → Bool, ∀ c ∈ degOneCNF [], NumberedHolds v c :=
  {term(tree, [])}

/-- Every size-17 design with a frequency-one label gives a model of `degOneCNF []`. -/
theorem model_of_freq_one {{D : Design 6}} (lin : Linear D) (sat : Saturated D)
    (size : D.card = 17) {{x : Label 6}} (hx : freq D x = 1) :
    ∃ v : ℕ → Bool, ∀ c ∈ degOneCNF [], NumberedHolds v c := by
  obtain ⟨G, hG⟩ := sorted_exists lin sat size hx
  obtain ⟨v, core, deg, supp, count, excess⟩ := common_model hG.lin hG.sat hG.card hG.pos
  exact ⟨v, degOneCNF_holds hG [] v core deg supp count excess (by simp)⟩

/-- **Size 17, degree one.** No linear saturated order-six design with 17 words
has a label of frequency one. -/
theorem no_freq_one {{D : Design 6}} (lin : Linear D) (sat : Saturated D) (size : D.card = 17) :
    ¬ ∃ x : Label 6, freq D x = 1 := by
  rintro ⟨x, hx⟩
  exact noModel_root (model_of_freq_one lin sat size hx)

#print axioms noModel_root
#print axioms model_of_freq_one
#print axioms no_freq_one

end LatinGap.PairEncoding.DegreeOne
"""
    Path(sys.argv[3]).write_text(src, encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
