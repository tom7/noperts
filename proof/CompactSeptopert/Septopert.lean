module

public import Compact.SpecialCharts

@[expose] public section

/-!
# The Septopert

The solid, and the regions near the identity that its main cover leaves to local charts: M, A, U and P (see `Compact/SpecialCharts.lean`), and G, for the views next to
`(11, 4, -3)`.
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

theorem symmetric_septopert : septopert.Symmetric := by decide

/-- The regions, in the order of the certificate. -/
def regions : List Region := [regionM, regionA, regionU, regionP, pointRegion 11 4 (-3) 16]

/-- The charts for G. -/
def specG : Spec := pointSpec septopert 11 4 (-3) 16

end CompactSeptopert

end
