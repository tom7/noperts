module

public import MinimalityExtra.NearShell
public import MinimalityExtra.VertexSplitting
public import Nopert

/-!
# Robust Noperts with every number of vertices from `n` on

`RobustNopertsFrom n` says that for every `N ≥ n` there is a robust Nopert with exactly `N` vertices.
`robustNopertsFrom_of_far_near` proves it from one solid with `n` vertices that is rigid to first order at every view, given that
its shadows fit into its shadows only for relative rotations by a small angle (the far part), and that for small angles they fit only
for equal orientations (the near part). The larger numbers come from splitting vertices (`rigidNopertGivesAllLargerNumbers`).
-/

@[expose] public section

namespace MinimalityExtra
open Matrix Noperts
open scoped RealInnerProductSpace

/-- **Robust Noperts with every number `N ≥ n` of vertices.** There are `N` points `w` and a radius `ε > 0` such that every family `x` of
`N` points with `‖x k - w k‖ < ε` has these properties: each `x k` is a vertex of the convex hull (so the solid has exactly `N` vertices),
the hull has interior points, and the solid is not Rupert. This is the conclusion of `RigidNopertGivesAllLargerNumbers`, without
assumptions on a starting solid. -/
def RobustNopertsFrom (n : ℕ) : Prop :=
  ∀ N : ℕ, n ≤ N → ∃ w : Fin N → ℝ³,
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin N → ℝ³, (∀ k, ‖x k - w k‖ < ε) →
      (∀ k, x k ∉ convexHull ℝ (x '' {l | l ≠ k})) ∧
      (interior (convexHull ℝ (Set.range x))).Nonempty ∧ ¬ IsRupert (Finset.univ.image x)

theorem RobustNopertsFrom.mono {n m : ℕ} (h : RobustNopertsFrom n) (hnm : n ≤ m) : RobustNopertsFrom m :=
  fun N hN => h N (hnm.trans hN)

/-- **A test for vertices.** If for each `i` some linear function is strictly larger at `v i` than at all other points, then every `v i` is
a vertex of the convex hull. -/
theorem notMem_convexHull_of_separated {ι : Type*} {v d : ι → ℝ³} (sep : ∀ i j, j ≠ i → ⟪d i, v j⟫ < ⟪d i, v i⟫) (i : ι) :
    v i ∉ convexHull ℝ (v '' {j | j ≠ i}) := by
  intro h
  have sub : convexHull ℝ (v '' {j | j ≠ i}) ⊆ {x | innerₛₗ ℝ (d i) x < ⟪d i, v i⟫} := by
    refine convexHull_min ?_ (convex_halfSpace_lt (innerₛₗ ℝ (d i)).isLinear _)
    rintro _ ⟨j, hj, rfl⟩
    exact sep i j hj
  exact lt_irrefl _ (show ⟪d i, v i⟫ < ⟪d i, v i⟫ from sub h)

/-- **From one solid with `n` vertices to all numbers `N ≥ n`.** The hypotheses are those of `robust_of_far_near`, and that every `v i`
is a vertex of the convex hull. -/
theorem robustNopertsFrom_of_far_near {n R : ℕ} {v : Fin n → ℝ³} (hr : RigidToFirstOrder v) (far : FitsOnlyWithin v R)
    (near : ∀ Ri ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ o,
      (3 * (R : ℝ) ^ 2 - 1) / ((R : ℝ) ^ 2 + 1) ≤ (Roᵀ * Ri).trace → ShadowFits v Ri o Ro → Ri = Ro)
    (vert : ∀ i, v i ∉ convexHull ℝ (v '' {j | j ≠ i})) : RobustNopertsFrom n := fun N hN => by
  obtain ⟨w, ε, hε, h⟩ := rigidNopertGivesAllLargerNumbers n v hr
    (fun Ri hRi Ro hRo o hf => near Ri hRi Ro hRo o (far Ri hRi Ro hRo o hf) hf) vert N hN
  refine ⟨w, ε, hε, fun x hx => ⟨(h x hx).1, ?_⟩⟩
  simpa [isNopert_iff] using (h x hx).2

end MinimalityExtra
