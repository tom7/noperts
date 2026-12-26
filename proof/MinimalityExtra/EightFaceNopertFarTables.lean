module

public import MinimalityExtra.EightFaceNopert
public import MinimalityExtra.FarFits
public import EightFaceNopert.SolidModel

/-!
# The Nopert with eight faces, given its far tables

If the far tables are valid, a shadow of the solid fits into a shadow of it only for small relative rotations (`fitsOnlyWithin_of_farTables`). So `EightFaceNopert.lean` applies. This
hypothesis is tested by the program `checkEightFaceNopertFar`, which is compiled code; the kernel does not check it.
-/

@[expose] public section

namespace MinimalityExtra.EightFaceNopert
open Noperts

/-- The points of the model are the vertices. -/
theorem den_mul_vertices : ∀ i : Fin 12,
    (den : ℚ) * _root_.EightFaceNopert.vertices i 0 = (pts.getD i (0, 0, 0)).1 ∧
    (den : ℚ) * _root_.EightFaceNopert.vertices i 1 = (pts.getD i (0, 0, 0)).2.1 ∧
    (den : ℚ) * _root_.EightFaceNopert.vertices i 2 = (pts.getD i (0, 0, 0)).2.2 := by
  decide +kernel

theorem toR3_vertices (i : Fin 12) : toR3 (_root_.EightFaceNopert.vertices i) = vert i := by
  have hd : (den : ℝ) ≠ 0 := by exact_mod_cast den_pos.ne'
  obtain ⟨h0, h1, h2⟩ := den_mul_vertices i
  obtain ⟨c0, c1, c2⟩ := coords i
  have h0' : (den : ℝ) * (_root_.EightFaceNopert.vertices i 0 : ℝ) = (pts.getD i (0, 0, 0)).1 := by exact_mod_cast h0
  have h1' : (den : ℝ) * (_root_.EightFaceNopert.vertices i 1 : ℝ) = (pts.getD i (0, 0, 0)).2.1 := by exact_mod_cast h1
  have h2' : (den : ℝ) * (_root_.EightFaceNopert.vertices i 2 : ℝ) = (pts.getD i (0, 0, 0)).2.2 := by exact_mod_cast h2
  ext j
  fin_cases j
  · simpa [toR3] using mul_left_cancel₀ hd (h0'.trans c0)
  · simpa [toR3] using mul_left_cancel₀ hd (h1'.trans c1)
  · simpa [toR3] using mul_left_cancel₀ hd (h2'.trans c2)

/-- **Fits of the solid have nearly the same orientation**, given valid far tables. -/
theorem fitsOnlyWithin_of_farTables (h : _root_.EightFaceNopert.FarTablesValid) : FitsOnlyWithin vert 768 := by
  rw [← funext toR3_vertices]
  refine MinimalityExtra.fitsOnlyWithin_of_farTables _root_.EightFaceNopert.vertices_sq_norm_bounds ?_
  rw [show (1 / ((768 : ℕ) : ℚ) ^ 2) = 1 / 768 ^ 2 by norm_num]
  exact h

/-- The solid is a robust Nopert, given valid far tables. -/
theorem eightFacesIsRobustNopert_of_farTables (h : _root_.EightFaceNopert.FarTablesValid) : EightFacesIsRobustNopert :=
  eightFacesIsRobustNopert_of_far (fitsOnlyWithin_of_farTables h)

/-- All solids whose eight planes are close to those of the solid have eight faces and are not Rupert, given valid far tables. -/
theorem nopertsWithEightFaces_of_farTables (h : _root_.EightFaceNopert.FarTablesValid) : NopertsWithEightFaces :=
  nopertsWithEightFaces_of_far (fitsOnlyWithin_of_farTables h)

end MinimalityExtra.EightFaceNopert
