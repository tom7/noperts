module

public import MinimalityExtra
public import MinimalityExtra.LeverPentagon

/-!
# A lever along an edge

Proof of `LeverAlongAnEdgeIsLocallyRupert`.

- `front_above`: In a quadrilateral outline of a solid that is not locally Rupert, the diagonal in front is above the other one.
- `one_hill`: the pentagon has one hill.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology NNReal
open Finset Filter

namespace MinimalityExtra

namespace LeverAlongAnEdge

open LeverPentagon (S signs fin5 not_two_peaks locallyRupert_of_outline nonneg_of_span)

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

/-- If `4` is higher than `0`, and `3` is higher than `2`, then the pentagon has one hill. -/
theorem one_hill {x : Fin 7 → ℝ³} {w m : ℝ³} (ho : HasOutline x w ![1, 0, 4, 3, 2]) (mw : 0 < ⟪m, w⟫) (m2 : ⟪m, x 2 - x 0⟫ = 0) (m1 : ⟪m, x 1 - x 0⟫ < 0)
    (m3 : ⟪m, x 3 - x 0⟫ ≤ 0) (m4 : ⟪m, x 4 - x 0⟫ ≤ 0) (h4 : ⟪x 0, w⟫ < ⟪x 4, w⟫) (h3 : ⟪x 2, w⟫ < ⟪x 3, w⟫) : IsLocallyRupert (univ.image x) := by
  have hr : Function.Injective (![1, 0, 4, 3, 2] : Fin 5 → Fin 7) := by decide
  obtain ⟨s, hs⟩ := signs hr ho
  have q012 : 0 < -s * det3 (x 1 - x 0) (x 2 - x 0) w := lt_of_lt_of_eq (hs 0 1 4 (by decide) (by decide)) (by simp only [S, det3]; simp; ring)
  have q024 : 0 < -s * det3 (x 2 - x 0) (x 4 - x 0) w := lt_of_lt_of_eq (hs 1 2 4 (by decide) (by decide)) (by simp only [S, det3]; simp; ring)
  have q014 : 0 < -s * det3 (x 1 - x 0) (x 4 - x 0) w := lt_of_lt_of_eq (hs 0 1 2 (by decide) (by decide)) (by simp only [S, det3]; simp; ring)
  have q124 : 0 < -s * det3 (x 2 - x 1) (x 4 - x 1) w := lt_of_lt_of_eq (hs 0 2 4 (by decide) (by decide)) (by simp only [S, det3]; simp; ring)
  have q023 : 0 < -s * det3 (x 2 - x 0) (x 3 - x 0) w := lt_of_lt_of_eq (hs 1 3 4 (by decide) (by decide)) (by simp only [S, det3]; simp; ring)
  have q013 : 0 < -s * det3 (x 1 - x 0) (x 3 - x 0) w := lt_of_lt_of_eq (hs 0 1 3 (by decide) (by decide)) (by simp only [S, det3]; simp; ring)
  have q123 : 0 < -s * det3 (x 2 - x 1) (x 3 - x 1) w := lt_of_lt_of_eq (hs 0 3 4 (by decide) (by decide)) (by simp only [S, det3]; simp; ring)
  have h1 : ⟪x 1, w⟫ < ⟪x 2, w⟫ ∨ ⟪x 1, w⟫ < ⟪x 0, w⟫ := by
    by_contra h
    push Not at h
    rcases le_total ⟪x 3, w⟫ ⟪x 4, w⟫ with k | k
    · exact not_two_peaks q012 q024 q014 q124 mw m2 m1.le m4 (.inl m1) h.2 h.1 h4.le (h3.le.trans k)
    · exact not_two_peaks q012 q023 q013 q123 mw m2 m1.le m3 (.inl m1) h.2 h.1 (h4.le.trans k) h3.le
  exact locallyRupert_of_outline (by decide) hr ho 2
    (fin5 (fun _ _ => h1) (fun _ _ => .inr h4) (fun h => absurd rfl h) (fun _ h => absurd rfl h) fun _ _ => .inl h3)

end LeverAlongAnEdge

open LeverAlongAnEdge in
theorem leverAlongAnEdgeIsLocallyRupert : LeverAlongAnEdgeIsLocallyRupert := by
  rintro x hx e he ⟨m, me, m2, m1, m3, m4⟩ Q above a4 a3
  by_contra hL
  have hQ : ∀ u ∈ Q, 0 ≤ ⟪u, e⟫ := by
    rintro u ⟨i, j, hi, ho, y, hy, z, hz, t, ht, k⟩
    have h : ⟪x 1, u⟫ ≤ ⟪x 5, u⟫ := (le_max_left _ _).trans ((front_above hx hL hi ho hy hz ht k).trans (min_le_left _ _))
    rw [real_inner_comm, inner_sub_left]
    linarith
  have e0 : 0 < ⟪e, e⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have up : ∀ {i j}, above i j → 0 < ⟪x i - x j, e⟫ := by
    rintro i j ⟨a, ha, h⟩
    have h1 := LeverPentagon.nonneg_of_span hQ h
    rw [inner_sub_left, real_inner_smul_left] at h1
    by_contra h2
    linarith [mul_nonneg ha (neg_nonneg.2 (not_lt.1 h2))]
  have near : ∀ {n : ℝ³}, 0 < ⟪n, e⟫ → ∀ᶠ w in 𝓝 e, 0 < ⟪n, w⟫ := fun {n} h => by
    have : Continuous fun w => ⟪n, w⟫ := by fun_prop
    exact this.continuousAt.eventually_const_lt h
  obtain ⟨w, ho, w1, w2, w3⟩ := ((mem_closure_iff_frequently.1 he).and_eventually ((near me).and ((near (up a4)).and (near (up a3))))).exists
  rw [inner_sub_left, sub_pos] at w2 w3
  exact hL (one_hill ho w1 m2 m1 m3 m4 w2 w3)

end MinimalityExtra
