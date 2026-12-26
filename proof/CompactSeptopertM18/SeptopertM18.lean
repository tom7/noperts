module

public import Compact.SpecialCharts
public import Compact.Similar
public import Compact.Shadow

@[expose] public section

/-!
# SeptopertM18

The solid, the frame of the certificate, and the regions near the identity that the main cover leaves to local charts (see
`Compact/SpecialCharts.lean`).
-/

namespace CompactSeptopertM18

open Compact Compact.Local

/-- The vertices of SeptopertM18: the permutations of `(-18, 9, 9)/32` and `(17, 3, 3)/32`, and `(-9, -9, -9)/32`. -/
noncomputable def vertices : Finset ℝ³ :=
  {!₂[-18/32, 9/32, 9/32], !₂[9/32, -18/32, 9/32], !₂[9/32, 9/32, -18/32],
   !₂[17/32, 3/32, 3/32], !₂[3/32, 17/32, 3/32], !₂[3/32, 3/32, 17/32],
   !₂[-9/32, -9/32, -9/32]}

/-- The solid in the frame of the certificate. As for the Septopert, the three edges at the vertex on the axis are parallel to the coordinate axes. -/
def septopertM18 : Solid where
  pts := [(-81, 81, 81), (81, -81, 81), (81, 81, -81), (37, -47, -47), (-47, 37, -47), (-47, -47, 37), (81, 81, 81)]
  m := 81
  unit := 12
  size := by decide
  hm := by decide
  solid := by decide

theorem image_vertices : vertices.image (axisReflection 27 192) = septopertM18.verts := by
  rw [Solid.verts_eq_toFinset]
  norm_num [vertices, axisReflection, septopertM18, vec, Finset.image_insert]

/-- The regions, in the order of the certificate. -/
abbrev regions : List Region := [regionM, regionU]

end CompactSeptopertM18

end
