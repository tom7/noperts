module

public import MinimalityExtra.FarFits
public import MinimalityExtra.Small10Near
public import Small10.SolidModel

/-!
# The solid with 10 vertices fits into itself only near the identity

`fitsOnlyWithin_of_farTables`: If the far tables of `small10` are valid (`Small10.FarTablesValid`), then a shadow of `small10` fits
into a shadow of `small10`, even with contact, only if the relative rotation has an angle of at most `2 arctan (1 / 96)`, about 1.2 degrees.
With the near part (`small10IsRobustNopert_of_far`) `small10` is then a robust Nopert (`small10IsRobustNopert_of_farTables`).
These implications are proved in Lean. Their hypothesis is verified by the program `checkSmall10Far`, which is compiled code.
-/

@[expose] public section

namespace MinimalityExtra.Small10Far
open Noperts

theorem toR3_vertices (i : Fin 10) : toR3 (_root_.Small10.vertices i) = (1 / 104 : ℝ) • small10 i := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    norm_num [toR3, _root_.Small10.vertices, _root_.Small10.pointsZ, small10]

/-- **Fits of `small10` have nearly the same orientation**, given valid far tables. -/
theorem fitsOnlyWithin_of_farTables (h : _root_.Small10.FarTablesValid) : FitsOnlyWithin small10 96 := by
  refine FitsOnlyWithin.of_smul (c := 1 / 104) ?_
  rw [← funext toR3_vertices]
  refine MinimalityExtra.fitsOnlyWithin_of_farTables _root_.Small10.vertices_sq_norm_bounds ?_
  rw [show (1 / ((96 : ℕ) : ℚ) ^ 2) = 1 / 96 ^ 2 by norm_num]
  exact h

/-- `small10` is a robust Nopert, given valid far tables. -/
theorem small10IsRobustNopert_of_farTables (h : _root_.Small10.FarTablesValid) : Small10IsRobustNopert :=
  small10IsRobustNopert_of_far (fitsOnlyWithin_of_farTables h)

end MinimalityExtra.Small10Far
