import Order17BaseAssertions

open DegreeFiveOClique.Census

private def form (op : String) (xs : List String) :=
  "(" ++ String.intercalate " " (op :: xs) ++ ")"

private def pb (op : String) (k : Nat) (xs : List String) :=
  form (form "_" (("pb" ++ op) :: toString k :: List.replicate xs.length "1")) xs

private def smt : BaseOps String where
  arc := fun u v => s!"a{u.val}_{v.val}"
  flag := fun j => s!"b{j.val+5}"
  neg := fun x => form "not" [x]
  any := form "or"
  all := fun xs => match xs with | [x] => x | _ => form "and" xs
  bothEqual := fun x y => form "=" [x,y]
  implies := fun x y => form "=>" [x,y]
  atLeast := pb "ge"
  atMost := pb "le"
  exactly := pb "eq"

def main : IO Unit := do
  let stdout ← IO.getStdout
  for s in [1,2] do
    for (row,idx) in (table s).toList.zipIdx do
      stdout.putStrLn s!"; row {s} {idx}"
      for x in baseAssertions smt s row do
        stdout.putStrLn (form "assert" [x])
