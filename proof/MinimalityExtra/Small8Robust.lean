module

public import MinimalityExtra.IntegerSolid
public import MinimalityExtra.Small8Views
public import MinimalityExtra.Small8RigidViews
public import Small8.SolidModel

/-!
# A robust Nopert with 8 vertices, given its far tables

`small8` has 8 vertices with integer coordinates below 100 and 12 triangular faces.

* `rigid_small8`: it is rigid to first order at every view.
* `small8_near`: if a shadow fits into a shadow, even with contact, and the relative rotation has an angle `θ` with
  `tan (θ / 2) ≤ 1 / 448` (up to 0.25 degrees), then the two copies have the same orientation.
* `small8_fitsOnlyWithin_of_farTables`: if the far tables are valid (`Small8.FarTablesValid`), a shadow fits into a shadow only for
  such small relative rotations.

So `small8` is a robust Nopert (`small8IsRobustNopert_of_farTables`), and there are robust Noperts with every number of vertices
from 8 on (`robustNopertsFrom_eight_of_farTables`), both given the far tables. That hypothesis is tested by the program
`checkSmall8Far`, which is compiled code; the kernel does not check it.
-/

@[expose] public section

namespace MinimalityExtra
open Matrix Noperts IntegerSolid
open scoped RealInnerProductSpace

/-- The vertices of the solid. -/
noncomputable def small8 : Fin 8 → ℝ³ :=
  ![!₂[-96, 17, 26], !₂[55, -97, 10], !₂[88, 28, 44], !₂[56, 83, 19], !₂[48, -44, 73], !₂[-12, -24, -58], !₂[-71, 25, 65],
    !₂[62, 69, -56]]

theorem small8_eq : small8 = points 8 Small8.pts := by
  funext i
  fin_cases i <;> simp [small8, points, IntegerSolid.vec, entry, Small8.pts]

/-- **The solid `small8` is rigid to first order at every view.** So it is not locally Rupert, and no solid with vertices close to its
vertices is. -/
theorem rigid_small8 : RigidToFirstOrder small8 := by
  rw [small8_eq]
  exact WideCover.rigid_of_covers (scaled_wide_points (Q := Small8Rigid.pts) rfl (by norm_num) (by decide +kernel))
    (zero_mem_points ![89564, 0, 106107, 0, 21536, 147750, 0, 0] (by decide +kernel) (by decide +kernel))
    Small8Rigid.root00 Small8Rigid.root01 Small8Rigid.root10 Small8Rigid.root11 Small8Rigid.root20 Small8Rigid.root21

/-- **No fit near the trivial poses, with an explicit radius.** The trace of `Roᵀ Ri` is `1 + 2 cos θ` for the angle `θ` of the relative
rotation, and the bound belongs to `tan (θ / 2) = 1 / 448`. -/
theorem small8_near : ∀ Ri ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ o,
    (3 * ((448 : ℕ) : ℝ) ^ 2 - 1) / (((448 : ℕ) : ℝ) ^ 2 + 1) ≤ (Roᵀ * Ri).trace → ShadowFits small8 Ri o Ro → Ri = Ro := by
  rw [small8_eq]
  exact near_points (D := Small8.dat) rfl Small8.rows_ok Small8.good (by decide)

/-- **Every point of `small8` is a vertex of the convex hull.** -/
theorem small8_notMem_convexHull : ∀ i, small8 i ∉ convexHull ℝ (small8 '' {j | j ≠ i}) := by
  rw [small8_eq]
  exact points_notMem_convexHull
    ![(-1, 0, 0), (0, -1, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 0, -1), (-1, 0, 1), (0, 1, -1)] (by decide +kernel)

/-- **Fits of `small8` have nearly the same orientation**, given valid far tables. -/
theorem small8_fitsOnlyWithin_of_farTables (h : _root_.Small8.FarTablesValid) : FitsOnlyWithin small8 448 := by
  rw [small8_eq]
  refine fitsOnlyWithin_points (q := _root_.Small8.vertices) (D := 112) (by decide +kernel) _root_.Small8.vertices_sq_norm_bounds ?_
  rw [show (1 / ((448 : ℕ) : ℚ) ^ 2) = 1 / 448 ^ 2 by norm_num]
  exact h

/-- **A robust Nopert with 8 vertices**, given by its vertices. It is not Rupert, and neither is any solid with vertices close to these. -/
def Small8IsRobustNopert : Prop :=
  let v : Fin 8 → ℝ³ := ![!₂[-96, 17, 26], !₂[55, -97, 10], !₂[88, 28, 44], !₂[56, 83, 19], !₂[48, -44, 73], !₂[-12, -24, -58],
    !₂[-71, 25, 65], !₂[62, 69, -56]]
  ¬ IsRupert (Finset.univ.image v) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 8 → ℝ³, (∀ i, ‖w i - v i‖ < ε) → ¬ IsRupert (Finset.univ.image w)

/-- `small8` is a robust Nopert, given valid far tables. -/
theorem small8IsRobustNopert_of_farTables (h : _root_.Small8.FarTablesValid) : Small8IsRobustNopert :=
  robust_of_far_near rigid_small8 (small8_fitsOnlyWithin_of_farTables h) small8_near

/-- **Robust Noperts with every number `N ≥ 8` of vertices**, given valid far tables of `small8`. -/
theorem robustNopertsFrom_eight_of_farTables (h : _root_.Small8.FarTablesValid) : RobustNopertsFrom 8 :=
  robustNopertsFrom_of_far_near rigid_small8 (small8_fitsOnlyWithin_of_farTables h) small8_near small8_notMem_convexHull

end MinimalityExtra
