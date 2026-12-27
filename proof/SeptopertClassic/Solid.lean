module

public import SeptopertClassic.Vertices
public import Compact.SpecialCharts
public import Compact.Similar
public import Compact.Shadow

@[expose] public section

/-!
# Septopert Classic

The solid, and the regions near the identity that its main cover leaves to local charts (see `Compact/SpecialCharts.lean`). Except for the mirror,
the special views are those along an edge, and curves of views where a face looks like a line.
-/

namespace SeptopertClassic

open Compact Compact.Local

/-- The solid, multiplied by `2²⁰`. -/
def solid : Solid where
  pts := [(-940638, 327651, 327651), (327651, -940638, 327651), (327651, 327651, -940638), (703968, 47788, 47788), (47788, 703968, 47788),
    (47788, 47788, 703968), (-514207, -514207, -514207)]
  m := 940638
  unit := 131072
  size := by decide
  hm := by decide
  solid := by decide

theorem image_vertices : (septopertClassic.image fun v => (2 ^ 20 : ℝ) • v) = solid.verts := by
  rw [Solid.verts_eq_toFinset]
  norm_num [septopertClassic, solid, vec, Finset.image_insert, ← WithLp.toLp_smul]

/-- The view along the edge from vertex 2 to vertex 6. The faces 0 2 6 and 1 2 6 look like lines here, and on the curves in the directions `B1` and `B2`. -/
def pointE : Point := { e := ⟨841858, 841858, -426431⟩, B1 := ⟨2 ^ 20, 0, -2 ^ 20⟩, B2 := ⟨0, -2 ^ 20, 2 ^ 20⟩, k := 16 }

/-- The view along the edge from vertex 0 to vertex 4. -/
def pointG : Point := { e := ⟨988426, 376317, -279863⟩, B1 := ⟨0, 0, 2 ^ 20⟩, B2 := ⟨0, 2 ^ 20, 0⟩, k := 8 }

/-- Views from which the face 0 2 6 looks like a line. -/
def curveW0 : Curve :=
  { e := ⟨841858, 841858, -426431⟩, B1 := ⟨0, 0, -2 ^ 20⟩, B2 := ⟨2 ^ 20, 0, -2 ^ 20⟩, t0 := 4, t1 := 48, d := 64, k := 16, q := 2 }

/-- Views from which the face 1 2 6 looks like a line. -/
def curveW1 : Curve :=
  { e := ⟨841858, 841858, -426431⟩, B1 := ⟨0, 0, -2 ^ 20⟩, B2 := ⟨0, -2 ^ 20, 2 ^ 20⟩, t0 := 28, t1 := 40, d := 64, k := 8, q := 2 }

/-- The regions, in the order of the certificate. -/
abbrev regions : List Region := [regionM, pointE.region, pointG.region, curveW0.region, curveW1.region]

end SeptopertClassic

end
