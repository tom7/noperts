module

public import Compact.Solid

@[expose] public section

/-! # The Septopert -/

namespace CompactSeptopert

open Compact

/-- The Septopert: the permutations of `(-7, 7, 7)` and `(3, -4, -4)`, and `(7, 7, 7)`. -/
def septopert : Solid where
  pts := [(-7, 7, 7), (7, -7, 7), (7, 7, -7), (3, -4, -4), (-4, 3, -4), (-4, -4, 3), (7, 7, 7)]
  m := 7
  size := by decide
  hm := by decide
  solid := by decide

theorem symmetric_septopert : septopert.Symmetric := by decide

end CompactSeptopert

end
