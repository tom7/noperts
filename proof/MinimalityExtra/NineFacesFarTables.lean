module

public import MinimalityExtra.NineFacesFar
public import MinimalityExtra.FarFits
public import NineFaces.SolidModel

/-!
# The solid with nine faces, given its far tables

If the far tables are valid (`NineFaces.FarTablesValid`), a shadow of the solid fits into a shadow of it, even with contact, only if the relative rotation has an angle of at most
`2 arctan (1 / 256)`, about 0.45 degrees (`fitsOnlyWithin_of_farTables`). So `NineFacesFar.lean` applies. This hypothesis is tested by the program `checkNineFacesFar`, which is compiled
code; the kernel does not check it.
-/

@[expose] public section

namespace MinimalityExtra.NineFacesFar
open Noperts

/-- The rational points times the common denominator are the integer points of `NineFacesRigid`. -/
theorem den_mul_vertices : ∀ i : Fin 14,
    (NineFaces.den : ℚ) * _root_.NineFaces.vertices i 0 = (NineFaces.pts.getD i (0, 0, 0)).1 ∧
    (NineFaces.den : ℚ) * _root_.NineFaces.vertices i 1 = (NineFaces.pts.getD i (0, 0, 0)).2.1 ∧
    (NineFaces.den : ℚ) * _root_.NineFaces.vertices i 2 = (NineFaces.pts.getD i (0, 0, 0)).2.2 := by
  decide +kernel

theorem toR3_vertices (i : Fin 14) : toR3 (_root_.NineFaces.vertices i) = nineVertices i := by
  have hd : (NineFaces.den : ℝ) ≠ 0 := by exact_mod_cast NineFacesNear.den_pos.ne'
  obtain ⟨h0, h1, h2⟩ := den_mul_vertices i
  have h0' : (NineFaces.den : ℝ) * (_root_.NineFaces.vertices i 0 : ℝ) = (NineFaces.pts.getD i (0, 0, 0)).1 := by exact_mod_cast h0
  have h1' : (NineFaces.den : ℝ) * (_root_.NineFaces.vertices i 1 : ℝ) = (NineFaces.pts.getD i (0, 0, 0)).2.1 := by exact_mod_cast h1
  have h2' : (NineFaces.den : ℝ) * (_root_.NineFaces.vertices i 2 : ℝ) = (NineFaces.pts.getD i (0, 0, 0)).2.2 := by exact_mod_cast h2
  rw [nineVertices, eq_inv_smul_iff₀ hd]
  ext j
  fin_cases j
  · simpa [toR3, WideCover.toR] using h0'
  · simpa [toR3, WideCover.toR] using h1'
  · simpa [toR3, WideCover.toR] using h2'

/-- **Fits of the solid with nine faces have nearly the same orientation**, given valid far tables. -/
theorem fitsOnlyWithin_of_farTables (h : _root_.NineFaces.FarTablesValid) : FitsOnlyWithin nineVertices 256 := by
  rw [← funext toR3_vertices]
  refine MinimalityExtra.fitsOnlyWithin_of_farTables _root_.NineFaces.vertices_sq_norm_bounds ?_
  rw [show (1 / ((256 : ℕ) : ℚ) ^ 2) = 1 / 256 ^ 2 by norm_num]
  exact h

/-- The solid with nine faces is a robust Nopert, given valid far tables. -/
theorem nineFacesIsRobustNopert_of_farTables (h : _root_.NineFaces.FarTablesValid) : NineFacesIsRobustNopert :=
  nineFacesIsRobustNopert_of_far (fitsOnlyWithin_of_farTables h)

/-- All solids whose nine planes are close to those of the solid with nine faces have nine faces and are not Rupert, given valid far tables. -/
theorem nopertsWithNineFaces_of_farTables (h : _root_.NineFaces.FarTablesValid) : NopertsWithNineFaces :=
  nopertsWithNineFaces_of_far (fitsOnlyWithin_of_farTables h)

/-- There is a solid with nine faces that is not Rupert, given valid far tables. -/
theorem existsNopertWithNineFaces_of_farTables (h : _root_.NineFaces.FarTablesValid) : ExistsNopertWithNineFaces :=
  existsNopertWithNineFaces_of_near (nopertsWithNineFaces_of_farTables h)

end MinimalityExtra.NineFacesFar
