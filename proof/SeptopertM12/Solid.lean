module

public import SeptopertM12.Vertices
public import Compact.SpecialCharts
public import Compact.Similar
public import Compact.Shadow

@[expose] public section

/-!
# SeptopertM12

The solid, the frame of the certificate, and the regions near the identity that the main cover leaves to local charts (see
`Compact/SpecialCharts.lean`).
-/

namespace SeptopertM12

open Compact Compact.Local

/-- The solid in the frame of the certificate. As for the Septopert, the three edges at the vertex on the axis are parallel to the coordinate axes. -/
def solid : Solid where
  pts := [(-9, 9, 9), (9, -9, 9), (9, 9, -9), (4, -5, -5), (-5, 4, -5), (-5, -5, 4), (9, 9, 9)]
  m := 9
  size := by decide
  hm := by decide
  solid := by decide

theorem verts_eq : verts = {!₂[-11/16, 7/16, 7/16], !₂[7/16, -11/16, 7/16], !₂[7/16, 7/16, -11/16], !₂[12/16, 3/16, 3/16], !₂[3/16, 12/16, 3/16],
    !₂[3/16, 3/16, 12/16], !₂[-5/16, -5/16, -5/16]} := by
  have e : ∀ a b c : ℚ, toR3 ![a, b, c] = !₂[(a : ℝ), b, c] := fun a b c => by ext k; fin_cases k <;> simp [toR3]
  have huniv : (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
  norm_num [verts, huniv, vertexQ, Finset.image_insert, e]

theorem image_vertices : verts.image (axisReflection 4 16) = solid.verts := by
  rw [Solid.verts_eq_toFinset]
  norm_num [verts_eq, axisReflection, solid, vec, Finset.image_insert]

/-- The regions, in the order of the certificate. -/
abbrev regions : List Region := [regionM, regionA, regionU, curveP.region]

end SeptopertM12

end
