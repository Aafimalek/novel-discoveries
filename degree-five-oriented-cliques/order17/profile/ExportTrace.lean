import Order17Indexed

open DegreeFiveOClique.Census CaseCNF.RawCircuit

-- Propose names and boundaries only. The generated Lean declarations
-- check every transition, so this executable is outside the trust base.
private def spelling : Input → String
  | .arc u v => s!"arc_{u.val}_{v.val}"
  | .flag j => s!"flag_{j.val}"
  | .degree eq inc v k b => s!"degree_{eq}_{inc}_{v.val}_{k}_{b}"
  | .extra u v k b => s!"extra_{u.val}_{v.val}_{k}_{b}"

private def definitions (job : Job) : List (Bool → Input) :=
  let tests := match job.leaf with
    | .unit | .base => []
    | .strong => strongTests
    | _ => surplusTests
  let extra := match job.leaf with
    | .cube z _ =>
      if job.s = 1 ∧ job.idx = 16 ∧ z.flags = 1 then
        nonanchorPairs.flatMap fun (u,v) => (List.range 3).map fun k => Input.extra u v (k+2)
      else []
    | _ => []
  (tests.map fun (eq,inc,v,k) => Input.degree eq inc v k) ++ extra

def main (args : List String) : IO Unit := do
  let [index] := args | throw (IO.userError "expected ledger index")
  let some i := index.toNat? | throw (IO.userError "invalid index")
  let some job := ledger[i]? | throw (IO.userError "unknown job")
  let mut st : Store Input := start
  let mut inputs := ((List.finRange 17).flatMap fun u =>
    ((List.finRange 17).filter (· != u)).map (Input.arc u)) ++ (List.finRange 12).map Input.flag
  let mut defs := definitions job
  let out ← IO.getStdout
  for x in job.program do
    let (l,t) := x {st with reversed := []}
    let u := (assertion l t).2
    let mut added := inputs.filterMap fun k => (u.names k).map fun id => (id,k)
    inputs := inputs.filter fun k => (u.names k).isNone
    if let key :: rest := defs then
      for sign in [true,false] do
        if let some id := u.names (key sign) then
          added := (id,key sign) :: added
          defs := rest
    let pairs := added.mergeSort (fun a b => a.1 ≤ b.1)
    out.putStrLn (String.intercalate " " ([toString u.next,toString u.reversed.length] ++
      pairs.map (fun (id,k) => s!"{spelling k}={id}")))
    st := u
  unless inputs.isEmpty && defs.isEmpty do throw (IO.userError "unallocated inputs")
