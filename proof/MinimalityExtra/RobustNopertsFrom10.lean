module

public import MinimalityExtra.Small10Far
public import MinimalityExtra.VertexSplitting

/-!
# Robust Noperts with every number of vertices from 10 on, given the far tables

`small10` has 10 vertices with integer coordinates. It is rigid to first order (`rigid_small10`), every `small10 i` is a vertex of its
convex hull (`small10_notMem_convexHull`), and, if its far tables are valid (`Small10.FarTablesValid`), a shadow fits into a shadow only
for equal orientations (`small10_shadowFits_eq`). Splitting vertices (`rigidNopertGivesAllLargerNumbers`) then gives
`RobustNopertsFrom10`. The hypothesis `Small10.FarTablesValid` is verified by the program `checkSmall10Far`, which is compiled code.
-/

@[expose] public section

namespace MinimalityExtra
open Matrix Noperts
open scoped RealInnerProductSpace

/-- **Robust Noperts with every number `N ≥ 10` of vertices.** There are `N` points `w` and a radius `ε > 0` such that every family `x` of
`N` points with `‖x k - w k‖ < ε` has these properties: each `x k` is a vertex of the convex hull (so the solid has exactly `N` vertices),
the hull has interior points, and the solid is not Rupert. This is the conclusion of `RigidNopertGivesAllLargerNumbers`, for all `N ≥ 10`
and without assumptions on a starting solid. -/
def RobustNopertsFrom10 : Prop :=
  ∀ N : ℕ, 10 ≤ N → ∃ w : Fin N → ℝ³,
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin N → ℝ³, (∀ k, ‖x k - w k‖ < ε) →
      (∀ k, x k ∉ convexHull ℝ (x '' {l | l ≠ k})) ∧
      (interior (convexHull ℝ (Set.range x))).Nonempty ∧ ¬ IsRupert (Finset.univ.image x)

/-- **Every point of `small10` is a vertex of the convex hull.** For each point there is a vector with small integer entries whose
inner product is strictly larger at this point than at all other points. -/
theorem small10_notMem_convexHull (i : Fin 10) : small10 i ∉ convexHull ℝ (small10 '' {j | j ≠ i}) := by
  let d : Fin 10 → ℝ³ := ![!₂[-1, 0, 1], !₂[0, -1, 0], !₂[0, -1, -2], !₂[1, 0, 0], !₂[0, 1, 1], !₂[0, 0, 1], !₂[0, -1, -1],
    !₂[-1, 0, 0], !₂[0, 1, 0], !₂[-1, 0, -1]]
  have sep : ∀ i j : Fin 10, j ≠ i → ⟪d i, small10 j⟫ < ⟪d i, small10 i⟫ := by
    intro i j hj
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | (norm_num [d, small10])
  intro h
  have sub : convexHull ℝ (small10 '' {j | j ≠ i}) ⊆ {x | innerₛₗ ℝ (d i) x < ⟪d i, small10 i⟫} := by
    refine convexHull_min ?_ (convex_halfSpace_lt (innerₛₗ ℝ (d i)).isLinear _)
    rintro _ ⟨j, hj, rfl⟩
    exact sep i j hj
  exact lt_irrefl _ (show ⟪d i, small10 i⟫ < ⟪d i, small10 i⟫ from sub h)

/-- If the shadows of `small10` fit into shadows only for relative rotations with `tan (θ / 2) ≤ 1 / 96`, then they fit only for equal
orientations. -/
theorem small10_shadowFits_eq (far : FitsOnlyWithin small10 96) :
    ∀ Ri ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ o,
      ShadowFits small10 Ri o Ro → Ri = Ro :=
  fun Ri hRi Ro hRo o hf => small10_near hRi hRo (by
    have := far Ri hRi Ro hRo o hf
    norm_num at this ⊢
    exact this) hf

/-- The robust Noperts with `N ≥ 10` vertices, if fits of `small10` have nearly the same orientation. -/
theorem robustNopertsFrom10_of_far (far : FitsOnlyWithin small10 96) : RobustNopertsFrom10 :=
  rigidNopertGivesAllLargerNumbers 10 small10 rigid_small10 (small10_shadowFits_eq far) small10_notMem_convexHull

/-- **Robust Noperts with every number `N ≥ 10` of vertices**, given valid far tables of `small10`. -/
theorem robustNopertsFrom10_of_farTables (h : _root_.Small10.FarTablesValid) : RobustNopertsFrom10 :=
  robustNopertsFrom10_of_far (Small10Far.fitsOnlyWithin_of_farTables h)

end MinimalityExtra
