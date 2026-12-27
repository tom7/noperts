module

public import SeptopertM18.Vertices
public import Compact.SpecialCharts
public import Compact.Similar
public import Compact.Shadow

@[expose] public section

/-!
# SeptopertM18

The solid, the frame of the certificate, and the regions near the identity that the main cover leaves to local charts (see
`Compact/SpecialCharts.lean`).
-/

namespace SeptopertM18

open Compact Compact.Local

/-- The solid in the frame of the certificate. As for the Septopert, the three edges at the vertex on the axis are parallel to the coordinate axes. -/
def solid : Solid where
  pts := [(-81, 81, 81), (81, -81, 81), (81, 81, -81), (37, -47, -47), (-47, 37, -47), (-47, -47, 37), (81, 81, 81)]
  m := 81
  unit := 12
  size := by decide
  hm := by decide
  solid := by decide

theorem image_vertices : septopert.image (axisReflection 27 192) = solid.verts := by
  rw [Solid.verts_eq_toFinset]
  norm_num [septopert, axisReflection, solid, vec, Finset.image_insert]

/-- The regions, in the order of the certificate. -/
abbrev regions : List Region := [regionM, regionU]

end SeptopertM18

end
