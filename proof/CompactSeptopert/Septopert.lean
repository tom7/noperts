module

public import Compact.SpecialCharts

@[expose] public section

/-!
# The Septopert

The solid, and the regions near the identity that its main cover leaves to local charts (see `Compact/SpecialCharts.lean`).
-/

namespace CompactSeptopert

open Compact Compact.Local

/-- The Septopert: the permutations of `(-7, 7, 7)` and `(3, -4, -4)`, and `(7, 7, 7)`. -/
def septopert : Solid where
  pts := [(-7, 7, 7), (7, -7, 7), (7, 7, -7), (3, -4, -4), (-4, 3, -4), (-4, -4, 3), (7, 7, 7)]
  m := 7
  size := by decide
  hm := by decide
  solid := by decide

/-- The regions, in the order of the certificate. -/
abbrev regions : List Region := [regionM, regionA, regionU, curveP.region]

end CompactSeptopert

end
