module

public import MinimalityExtra.Small14Far
public import MinimalityExtra.VertexSplitting

/-!
# Robust Noperts with every number of vertices from 14 on, given the far tables

`small14` has 14 vertices with integer coordinates. It is rigid to first order (`rigid_small14`), every `small14 i` is a vertex of its
convex hull (`small14_notMem_convexHull`), and, if its far tables are valid (`Small14.FarTablesValid`), a shadow fits into a shadow only
for equal orientations (`small14_shadowFits_eq`). Splitting vertices (`rigidNopertGivesAllLargerNumbers`) then gives
`RobustNopertsFrom14`. The hypothesis `Small14.FarTablesValid` is verified by the program `checkSmall14Far`, which is compiled code.
-/

@[expose] public section

namespace MinimalityExtra
open Matrix Noperts
open scoped RealInnerProductSpace

/-- **Robust Noperts with every number `N ≥ 14` of vertices.** There are `N` points `w` and a radius `ε > 0` such that every family `x` of
`N` points with `‖x k - w k‖ < ε` has these properties: each `x k` is a vertex of the convex hull (so the solid has exactly `N` vertices),
the hull has interior points, and the solid is not Rupert. This is the conclusion of `RigidNopertGivesAllLargerNumbers`, for all `N ≥ 14`
and without assumptions on a starting solid. -/
def RobustNopertsFrom14 : Prop :=
  ∀ N : ℕ, 14 ≤ N → ∃ w : Fin N → ℝ³,
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin N → ℝ³, (∀ k, ‖x k - w k‖ < ε) →
      (∀ k, x k ∉ convexHull ℝ (x '' {l | l ≠ k})) ∧
      (interior (convexHull ℝ (Set.range x))).Nonempty ∧ ¬ IsRupert (Finset.univ.image x)

/-- **Every point of `small14` is a vertex of the convex hull.** For each point there is a vector with entries in `{-1, 0, 1, 2}` whose
inner product is strictly larger at this point than at all other points. -/
theorem small14_notMem_convexHull (i : Fin 14) : small14 i ∉ convexHull ℝ (small14 '' {j | j ≠ i}) := by
  let d : Fin 14 → ℝ³ := ![!₂[0, 1, -1], !₂[1, -1, 0], !₂[1, 0, 1], !₂[-1, 0, 1], !₂[1, 1, -1], !₂[1, 1, 0], !₂[0, 0, -1],
    !₂[0, -1, -1], !₂[-1, 1, 1], !₂[-1, 0, 2], !₂[1, 0, 0], !₂[-1, 0, -1], !₂[-1, -1, 0], !₂[1, -1, -1]]
  have sep : ∀ i j : Fin 14, j ≠ i → ⟪d i, small14 j⟫ < ⟪d i, small14 i⟫ := by
    intro i j hj
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | (norm_num [d, small14])
  intro h
  have sub : convexHull ℝ (small14 '' {j | j ≠ i}) ⊆ {x | innerₛₗ ℝ (d i) x < ⟪d i, small14 i⟫} := by
    refine convexHull_min ?_ (convex_halfSpace_lt (innerₛₗ ℝ (d i)).isLinear _)
    rintro _ ⟨j, hj, rfl⟩
    exact sep i j hj
  exact lt_irrefl _ (show ⟪d i, small14 i⟫ < ⟪d i, small14 i⟫ from sub h)

/-- If the shadows of `small14` fit into shadows only for relative rotations with `tan (θ / 2) ≤ 1 / 64`, then they fit only for equal
orientations. -/
theorem small14_shadowFits_eq (far : FitsOnlyWithin small14 64) :
    ∀ Ri ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ o,
      ShadowFits small14 Ri o Ro → Ri = Ro :=
  fun Ri hRi Ro hRo o hf => small14_near hRi hRo (by
    have := far Ri hRi Ro hRo o hf
    norm_num at this ⊢
    exact this) hf

/-- The robust Noperts with `N ≥ 14` vertices, if fits of `small14` have nearly the same orientation. -/
theorem robustNopertsFrom14_of_far (far : FitsOnlyWithin small14 64) : RobustNopertsFrom14 :=
  rigidNopertGivesAllLargerNumbers 14 small14 rigid_small14 (small14_shadowFits_eq far) small14_notMem_convexHull

/-- **Robust Noperts with every number `N ≥ 14` of vertices**, given valid far tables of `small14`. -/
theorem robustNopertsFrom14_of_farTables (h : _root_.Small14.FarTablesValid) : RobustNopertsFrom14 :=
  robustNopertsFrom14_of_far (Small14Far.fitsOnlyWithin_of_farTables h)

end MinimalityExtra
