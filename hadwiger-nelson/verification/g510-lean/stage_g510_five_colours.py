"""Stage the pinned five-colouring as a small kernel proof over the G510 shards."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path

from audit_g510_raw_bridge import geometry_pairs

COLOURS_SHA = "82db584b3f68ffe0a4b84be3bc0717c95f91f439f2b07465c8ea939d08d79184"


def check_witness(colours, pairs):
    if len(colours) != 510 or any(type(colour) is not int or not 0 <= colour < 5 for colour in colours):
        raise ValueError("expected exactly 510 colours from 0 to 4")
    if len(pairs) != 2504 or len(set(pairs)) != 2504:
        raise ValueError("expected 2504 distinct geometry edges")
    if any(not 0 <= u < v < 510 for u, v in pairs):
        raise ValueError("invalid geometry endpoints")
    for u, v in pairs:
        if colours[u] == colours[v]:
            raise ValueError(f"monochromatic geometry edge {(u, v)}")


def stage(colours_path, geometry, output, *, packed=False):
    data = colours_path.read_bytes()
    if sha256(data).hexdigest() != COLOURS_SHA:
        raise ValueError("five-colour data does not match the pinned witness")
    colours = json.loads(data)
    pairs = geometry_pairs(geometry)
    check_witness(colours, pairs)
    chunks = [colours[start:start + 30] for start in range(0, len(colours), 30)]
    literals = ",\n  ".join(", ".join(map(str, chunk)) for chunk in chunks)
    lookup = f"""def fiveColourTable : Array (Fin 5) := #[
  {literals}
]

def fiveColour (v : Fin 510) : Fin 5 := fiveColourTable[v.val]?.getD 0

theorem fiveColourTable_size : fiveColourTable.size = 510 := by decide +kernel
"""
    size_audit = "#print axioms fiveColourTable_size\n"
    if packed:
        word = sum(colour << (3 * i) for i, colour in enumerate(colours))
        if [(word // 8**i) % 8 for i in range(510)] != colours:
            raise ValueError("packed word does not reproduce the pinned witness")
        lookup = f"""def fiveColourWord : Nat := {word}

def fiveColour (v : Fin 510) : Fin 5 :=
  let c := (fiveColourWord >>> (3 * v.val)) % 8
  ⟨c % 5, Nat.mod_lt _ (by decide)⟩
"""
        size_audit = ""
    statement = "(fun e => decide (fiveColour e.1 ≠ fiveColour e.2)) = true"
    local_proofs = "\n".join(
        f"private theorem colour{shard:02d} : edges{shard:02d}.all {statement} := by\n"
        "  decide +kernel\n"
        for shard in range(11)
    )
    simp_rows = ", ".join(f"colour{shard:02d}" for shard in range(11))
    text = f"""import G510Edges

namespace HN.G510
set_option maxRecDepth 20000
set_option maxHeartbeats 0

{lookup}
{local_proofs}

theorem fiveColour_is_proper : ∀ e ∈ edges, fiveColour e.1 ≠ fiveColour e.2 := by
  intro e he
  have h : edges.all {statement} := by
    simp only [edges, List.all_append, {simp_rows}, Bool.and_self]
  exact of_decide_eq_true (List.all_eq_true.mp h e he)

{size_audit}#print axioms fiveColour_is_proper

end HN.G510
"""
    with output.open("x", encoding="utf-8", newline="\n") as file:
        file.write(text)
    print(f"{COLOURS_SHA}  {colours_path.name}")
    print(f"{sha256(output.read_bytes()).hexdigest()}  {output.name}")
    print(f"Checked 2504 distinct geometry edges and 510 colours. Class sizes: "
          f"{[colours.count(i) for i in range(5)]}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("colours", type=Path)
    parser.add_argument("geometry", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--packed", action="store_true")
    args = parser.parse_args()
    stage(args.colours, args.geometry, args.output, packed=args.packed)
