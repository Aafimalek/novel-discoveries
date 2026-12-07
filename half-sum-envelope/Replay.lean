import RunBounds

open HalfSum

/-- Each segment begins at the previous checked value. The segment function
is the same exact natural-number recurrence used in the formalization. -/
def checkSegment (n x m expected : Nat) : IO Unit := do
  if HalfSum.run n x (m-n) != expected then
    throw (IO.userError s!"orbit mismatch at index {m}")
  IO.println s!"a({m}) = {expected}"

def main : IO Unit := do
  checkSegment 1 1 182842696 551118563
  checkSegment 182842696 551118563 4940022444 11193746087
  checkSegment 4940022444 11193746087 15789912388 24491044223
