module

public import CompactSeptopert.Solid

@[expose] public section

/-! # The Septopert, as a member of the family -/

namespace CompactSeptopert

/-- The Septopert: the permutations of `(-7, 7, 7)` and `(3, -4, -4)`, and `(7, 7, 7)`. It is an instance only in the files about this solid,
so that proofs for several solids can be imported together. -/
@[reducible] def septopert : Solid where
  a := -7
  b := 7
  c := 3
  d := -4
  e := 7
  m := 7
  size := by decide
  solid := by decide

end CompactSeptopert

end
