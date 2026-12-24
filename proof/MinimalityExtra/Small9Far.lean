module

public import MinimalityExtra.FarFits
public import MinimalityExtra.RobustNopertsFrom
public import MinimalityExtra.Small9Near
public import Small9.SolidModel

/-!
# The solid with 9 vertices fits into itself only near the identity

`fitsOnlyWithin_of_farTables`: If the far tables of `small9` are valid (`Small9.FarTablesValid`), then a shadow of `small9` fits
into a shadow of `small9`, even with contact, only if the relative rotation has an angle of at most `2 arctan (1 / 176)`, about 0.65 degrees.
With the near part (`small9IsRobustNopert_of_far`) `small9` is then a robust Nopert (`small9IsRobustNopert_of_farTables`),
and there are robust Noperts with every number of vertices from 9 on (`robustNopertsFrom_nine_of_farTables`).
These implications are proved in Lean. Their hypothesis is verified by the program `checkSmall9Far`, which is compiled code.
-/

@[expose] public section

namespace MinimalityExtra.Small9Far
open Matrix Noperts
open scoped RealInnerProductSpace

theorem toR3_vertices (i : Fin 9) : toR3 (_root_.Small9.vertices i) = (1 / 100 : ℝ) • small9 i := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    norm_num [toR3, _root_.Small9.vertices, _root_.Small9.pointsZ, small9]

/-- **Fits of `small9` have nearly the same orientation**, given valid far tables. -/
theorem fitsOnlyWithin_of_farTables (h : _root_.Small9.FarTablesValid) : FitsOnlyWithin small9 176 := by
  refine FitsOnlyWithin.of_smul (c := 1 / 100) ?_
  rw [← funext toR3_vertices]
  refine MinimalityExtra.fitsOnlyWithin_of_farTables _root_.Small9.vertices_sq_norm_bounds ?_
  rw [show (1 / ((176 : ℕ) : ℚ) ^ 2) = 1 / 176 ^ 2 by norm_num]
  exact h

/-- `small9` is a robust Nopert, given valid far tables. -/
theorem small9IsRobustNopert_of_farTables (h : _root_.Small9.FarTablesValid) : Small9IsRobustNopert :=
  small9IsRobustNopert_of_far (fitsOnlyWithin_of_farTables h)

/-- **Every point of `small9` is a vertex of the convex hull.** For each point there is a vector with entries in `{-1, 0, 1}` whose
inner product is strictly larger at this point than at all other points. -/
theorem small9_notMem_convexHull : ∀ i, small9 i ∉ convexHull ℝ (small9 '' {j | j ≠ i}) := by
  let d : Fin 9 → ℝ³ := ![!₂[0, 0, 1], !₂[0, 0, -1], !₂[-1, 0, 0], !₂[0, -1, 0], !₂[1, 1, 0], !₂[1, 0, 1], !₂[0, 1, 0],
    !₂[1, 0, 0], !₂[-1, -1, 0]]
  refine notMem_convexHull_of_separated (d := d) fun i j hj => ?_
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | (norm_num [d, small9])

/-- **Robust Noperts with every number `N ≥ 9` of vertices**, given valid far tables of `small9`. -/
theorem robustNopertsFrom_nine_of_farTables (h : _root_.Small9.FarTablesValid) : RobustNopertsFrom 9 :=
  robustNopertsFrom_of_far_near rigid_small9 (fitsOnlyWithin_of_farTables h)
    (fun _ hRi _ hRo _ hn hf => small9_near hRi hRo (by norm_num at hn ⊢; exact hn) hf) small9_notMem_convexHull

end MinimalityExtra.Small9Far
