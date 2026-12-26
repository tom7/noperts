module

public import Compact.SpecialCharts
public import Compact.Similar
public import Compact.Shadow

@[expose] public section

/-!
# SeptopertM12

The solid, the frame of the certificate, and the regions near the identity that the main cover leaves to local charts (see
`Compact/SpecialCharts.lean`).
-/

namespace CompactSeptopertM12

open Compact Compact.Local

/-- The vertices of SeptopertM12: the permutations of `(-11, 7, 7)/16` and `(12, 3, 3)/16`, and `(-5, -5, -5)/16`. -/
noncomputable def vertices : Finset ℝ³ :=
  {!₂[-11/16, 7/16, 7/16], !₂[7/16, -11/16, 7/16], !₂[7/16, 7/16, -11/16],
   !₂[12/16, 3/16, 3/16], !₂[3/16, 12/16, 3/16], !₂[3/16, 3/16, 12/16],
   !₂[-5/16, -5/16, -5/16]}

/-- The solid in the frame of the certificate. As for the Septopert, the three edges at the vertex on the axis are parallel to the coordinate axes. -/
def septopertM12 : Solid where
  pts := [(-9, 9, 9), (9, -9, 9), (9, 9, -9), (4, -5, -5), (-5, 4, -5), (-5, -5, 4), (9, 9, 9)]
  m := 9
  size := by decide
  hm := by decide
  solid := by decide

theorem image_vertices : vertices.image (axisReflection 4 16) = septopertM12.verts := by
  rw [Solid.verts_eq_toFinset]
  norm_num [vertices, axisReflection, septopertM12, vec, Finset.image_insert]

/-- The regions, in the order of the certificate. -/
abbrev regions : List Region := [regionM, regionA, regionU, curveP.region]

end CompactSeptopertM12

end
