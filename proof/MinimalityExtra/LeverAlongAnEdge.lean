module

public import MinimalityExtra
public import MinimalityExtra.LeverPentagon

/-!
# A lever along an edge

Proof of `LeverAlongAnEdgeIsLocallyRupert`.

- `front_above`: In a quadrilateral outline of a solid that is not locally Rupert, the diagonal in front is above the other one.
- `outline_of_cross`: outlines from the coordinates of the shadow.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology NNReal
open Finset Filter

namespace MinimalityExtra

namespace LeverAlongAnEdge

open LeverPentagon (locallyRupert_of_outline)

theorem inner_le_of_segment {a b y u : ℝ³} {M : ℝ} (hy : y ∈ segment ℝ a b) (ha : ⟪a, u⟫ ≤ M) (hb : ⟪b, u⟫ ≤ M) : ⟪y, u⟫ ≤ M := by
  obtain ⟨p, q, p0, q0, pq, rfl⟩ := hy
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc _ ≤ p * M + q * M := add_le_add (mul_le_mul_of_nonneg_left ha p0) (mul_le_mul_of_nonneg_left hb q0)
    _ = M := by rw [← add_mul, pq, one_mul]

theorem le_inner_of_segment {a b y u : ℝ³} {M : ℝ} (hy : y ∈ segment ℝ a b) (ha : M ≤ ⟪a, u⟫) (hb : M ≤ ⟪b, u⟫) : M ≤ ⟪y, u⟫ := by
  have := inner_le_of_segment (u := -u) (M := -M) hy (by rw [inner_neg_right]; linarith) (by rw [inner_neg_right]; linarith)
  rw [inner_neg_right] at this
  linarith

/-- The diagonal in front, from `r 1` to `r 3`, is above the diagonal from `r 0` to `r 2`. -/
theorem front_above {x : Fin 7 → ℝ³} (hx : Function.Injective x) (hL : ¬ IsLocallyRupert (univ.image x)) {u y z : ℝ³} {t : ℝ} {r : Fin 4 → Fin 7}
    (hr : Function.Injective r) (ho : HasOutline x u r) (hy : y ∈ segment ℝ (x (r 1)) (x (r 3))) (hz : z ∈ segment ℝ (x (r 0)) (x (r 2))) (ht : 0 < t)
    (e : y - z = t • u) : max ⟪x (r 0), u⟫ ⟪x (r 2), u⟫ ≤ min ⟪x (r 1), u⟫ ⟪x (r 3), u⟫ := by
  refine (quadrilateralOutlineAlternates x u _ hx hr ho hL).resolve_left fun h => ?_
  have h1 := inner_le_of_segment (u := u) hy (le_max_left _ _) (le_max_right _ _)
  have h2 := le_inner_of_segment (u := u) hz (min_le_left _ _) (min_le_right _ _)
  have h3 : ⟪y - z, u⟫ = t * ⟪u, u⟫ := by rw [e, real_inner_smul_left]
  rw [inner_sub_left] at h3
  linarith [mul_pos ht (real_inner_self_pos.2 ho.1)]

/-- Outlines from the coordinates of the shadow. The coordinates are the products with `m₁` and `m₂`, which are perpendicular to the view. -/
theorem outline_of_cross {n k : ℕ} {x : Fin n → ℝ³} {w m₁ m₂ : ℝ³} (S T : Fin n → ℝ) (hw : w ≠ 0) (h1 : ⟪m₁, w⟫ = 0) (h2 : ⟪m₂, w⟫ = 0) (hS : ∀ j, ⟪m₁, x j⟫ = S j)
    (hT : ∀ j, ⟪m₂, x j⟫ = T j) {c : Fin (k + 1) → Fin n}
    (h : ∀ i j, j ≠ c i → j ≠ c (i + 1) → 0 < (S (c (i + 1)) - S (c i)) * (T j - T (c i)) - (T (c (i + 1)) - T (c i)) * (S j - S (c i))) : HasOutline x w c := by
  refine ⟨hw, fun i => ⟨(T (c (i + 1)) - T (c i)) • m₁ - (S (c (i + 1)) - S (c i)) • m₂, ?_, ?_, fun j j1 j2 => ?_⟩⟩
  · rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, h1, h2]; ring
  · rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_sub_right, inner_sub_right, hS, hS, hT, hT]; ring
  · rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_sub_right, inner_sub_right, hS, hS, hT, hT]
    linarith [h i j j1 j2]

end LeverAlongAnEdge

open LeverAlongAnEdge LeverPentagon in
theorem leverAlongAnEdgeIsLocallyRupert : LeverAlongAnEdgeIsLocallyRupert := by
  rintro x hx e Q hQ
  by_contra hL
  have e0 : 0 < ⟪e, e⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  obtain ⟨k, c, hc, he, p, hp⟩ := hQ e e0 <| by
    rintro u ⟨i, j, hi, ho, y, hy, z, hz, t, ht, k⟩
    have h : ⟪x 1, u⟫ ≤ ⟪x 5, u⟫ := (le_max_left _ _).trans ((front_above hx hL hi ho hy hz ht k).trans (min_le_left _ _))
    rw [inner_sub_left]
    linarith
  have near : ∀ a b : ℝ³, ⟪e, a⟫ < ⟪e, b⟫ → ∀ᶠ w in 𝓝 e, ⟪a, w⟫ < ⟪b, w⟫ := fun a b h => by
    rw [real_inner_comm, real_inner_comm b] at h
    exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) h
  have ev : ∀ᶠ w in 𝓝 e, ∀ i, i ≠ p → i ≠ p + 1 → ⟪x (c i), w⟫ < ⟪x (c (i - 1)), w⟫ ∨ ⟪x (c i), w⟫ < ⟪x (c (i + 1)), w⟫ := by
    refine eventually_all.2 fun i => ?_
    by_cases h1 : i = p
    · exact .of_forall fun _ h => absurd h1 h
    by_cases h2 : i = p + 1
    · exact .of_forall fun _ _ h => absurd h2 h
    rcases hp i h1 h2 with h | h
    · exact (near _ _ h).mono fun _ h _ _ => .inl h
    · exact (near _ _ h).mono fun _ h _ _ => .inr h
  obtain ⟨w, ho, hw⟩ := ((mem_closure_iff_frequently.1 he).and_eventually ev).exists
  exact hL (locallyRupert_of_outline (Nat.le_add_left 2 k) hc ho p hw)

end MinimalityExtra
