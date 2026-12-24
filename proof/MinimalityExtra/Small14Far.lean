module

public import MinimalityExtra.FarFits
public import MinimalityExtra.SmallNoperts
public import Small14.SolidModel

/-!
# The solid with 14 vertices fits into itself only near the identity

`fitsOnlyWithin_of_farTables`: If the far tables of `small14` are valid (`Small14.FarTablesValid`), then a shadow of `small14` fits
into a shadow of `small14`, even with contact, only if the relative rotation has an angle of at most `2 arctan (1 / 64)`, about 1.79 degrees.
With the near part (`small14IsRobustNopert_of_far`) `small14` is then a robust Nopert (`small14IsRobustNopert_of_farTables`).
These implications are proved in Lean. Their hypothesis is verified by the program `checkSmall14Far`, which is compiled code.
-/

@[expose] public section

namespace MinimalityExtra.Small14Far
open Noperts

theorem toR3_vertices (i : Fin 14) : toR3 (_root_.Small14.vertices i) = (1 / 101 : ℝ) • small14 i := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    norm_num [toR3, _root_.Small14.vertices, _root_.Small14.pointsZ, small14]

/-- **Fits of `small14` have nearly the same orientation**, given valid far tables. -/
theorem fitsOnlyWithin_of_farTables (h : _root_.Small14.FarTablesValid) : FitsOnlyWithin small14 64 := by
  refine FitsOnlyWithin.of_smul (c := 1 / 101) ?_
  rw [← funext toR3_vertices]
  refine MinimalityExtra.fitsOnlyWithin_of_farTables _root_.Small14.vertices_sq_norm_bounds ?_
  rw [show (1 / ((64 : ℕ) : ℚ) ^ 2) = 1 / 64 ^ 2 by norm_num]
  exact h

/-- `small14` is a robust Nopert, given valid far tables. -/
theorem small14IsRobustNopert_of_farTables (h : _root_.Small14.FarTablesValid) : Small14IsRobustNopert :=
  small14IsRobustNopert_of_far (fitsOnlyWithin_of_farTables h)

end MinimalityExtra.Small14Far
