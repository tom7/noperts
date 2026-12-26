module

public import SeptopertM12.Vertices
public import Pipeline.KCapChart

@[expose] public section

/-!
# SeptopertM12

The 7-vertex solid SeptopertM12: permutations of (-11, 7, 7), (12, 3, 3), (-5, -5, -5) over 16, from `Vertices.lean`
(`search/h12/h12-model.txt`), with the 3-fold axis (1, 1, 1).
-/

namespace SeptopertM12
open Noperts

/-- Blend of the certificates (`capcert-m12` adds it to every chart): v₄'s image on the segment
v₀ v₅ at t*, (9/14) v₀ + (5/14) v₅. -/
def arcBlends : List (ℕ × ℕ × ℚ) := [(0, 5, 5 / 14)]

noncomputable def poly : Polyhedron (Fin 7) ℝ³ := ⟨fun i => toR3 (vertexQ i)⟩

/-- The solid. -/
noncomputable def solid : Set ℝ³ := poly.hull

end SeptopertM12

end
