/- Unchecked, Init-only draft of the parser chunking law. This proves
nothing about a concrete byte transition until it is defined and related
to the loader; it is only the generic streaming composition layer. -/
namespace ES33.CanonicalStream

def feed {S : Type} (step : S → UInt8 → Option S) :
    S → List UInt8 → Option S
  | s, [] => some s
  | s, x :: xs => (step s x).bind (fun t => feed step t xs)

theorem feed_append {S : Type} (step : S → UInt8 → Option S)
    (s : S) (xs ys : List UInt8) :
    feed step s (xs ++ ys) = (feed step s xs).bind (fun t => feed step t ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases h : step s x <;> simp [feed,h,ih]

def feedChunks {S : Type} (step : S → UInt8 → Option S) :
    S → List (List UInt8) → Option S
  | s, [] => some s
  | s, x :: xs => (feed step s x).bind (fun t => feedChunks step t xs)

theorem feedChunks_flatten {S : Type} (step : S → UInt8 → Option S)
    (s : S) (chunks : List (List UInt8)) :
    feedChunks step s chunks = feed step s chunks.flatten := by
  induction chunks generalizing s with
  | nil => rfl
  | cons x xs ih =>
    change (feed step s x).bind (fun t => feedChunks step t xs) =
      feed step s (x ++ xs.flatten)
    rw [feed_append]
    cases h : feed step s x <;> simp [h,ih]

#print axioms feed_append
#print axioms feedChunks_flatten

end ES33.CanonicalStream
