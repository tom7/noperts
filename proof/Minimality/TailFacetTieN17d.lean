/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.TailFacetTieN17c

@[expose] public section

/-!
# TailFacetTieN17d: A304 kills of `z4 < z0`, `h02`-strict `z4 = z0`, and `f3 = 0` on `Open8`

* **A304 Theorem 1 (`z0_le_z4_of_no_d1`):** `Open8`'s `no-d1` hypothesis implies
  `⟪x 0, wN x (omega3 x)⟫ ≤ ⟪x 4, wN x (omega3 x)⟫` unconditionally.
* **A304 Theorem 2 (`z0_lt_z4_of_h02_strict`, `z4_eq_z0_forces_ray`):**
  When `⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫`, `z0 < z4` strictly; when `z4 = z0`,
  `⟪x 0, x 3 - x 6⟫ = ⟪x 2, x 3 - x 6⟫` and `∃ γ > 0, x 4 - x 0 = γ • F.N 7`.
* **A304 §2 (`f3_zero_absorb`):** When `⟪F.N 3, wN x (omega3 x)⟫ = 0`, explicit tilts
  `d ∈ span(e0, e1, e2)` close `Gen.LexAny F` unless `F1a ∨ F1b ∨ F2`.
* **Narrowed `TailFacetTieW63Open10` and `W63Open9_of10`:**
  Reduces `TailFacetTieW63Open9` to `(F1a ∨ F1b ∨ F2)` (with `0 < ⟪F.N 3, wN x o3⟫` for
  `F1a`/`F1b` and `⟪F.N 3, wN x o3⟫ < 0` for `F2`) or the codimension-3 ray
  `(⟪x 0, x 3 - x 6⟫ = ⟪x 2, x 3 - x 6⟫ ∧ ∃ γ > 0, x 4 - x 0 = γ • F.N 7)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace

namespace Minimality.TailFacetTieN17d

open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24
  Minimality.TailFacetTieZ8 Minimality.TailFacetTieN17 Minimality.TailFacetTieN17b
  Minimality.TailFacetTieN17c Minimality.TailSplit Minimality.TailK2Close
  Minimality.T24.Corner Minimality.Frame Minimality.ResidueRWindow Minimality.TailFacetTieWeak

variable {x : Fin 7 → ℝ³}

/-- **A304 Theorem 1:** `no-d1` on `Open8` forces `⟪x 0, wN x o3⟫ ≤ ⟪x 4, wN x o3⟫`. -/
theorem z0_le_z4_of_no_d1 {s t o3 o4 o5 : ℝ}
    (F : S0xFac 9 s0x_S24 x) (h : YCham x s t o3 o4 o5) (hr : Yf x 3 2 = 1) (hc : Yf x 4 2 ≤ 1)
    (hns : ¬ ∃ d1 : ℝ³, ⟪F.N 0, d1⟫ < 0 ∧ 0 < ⟪F.N 8, d1⟫ ∧ ⟪x 4 - x 0, d1⟫ < 0 ∧
        (0 < ⟪F.N 7, d1⟫ ∨ ⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫)) :
    ⟪x 0, wN x o3⟫ ≤ ⟪x 4, wN x o3⟫ := by
  by_contra hlt
  push Not at hlt
  have hw0 : ⟪F.N 0, wN x o3⟫ < 0 := w_f0 F h.po3
  have hw7 : ⟪F.N 7, wN x o3⟫ = 0 := w_f7 F h hr
  have hw8 : 0 < ⟪F.N 8, wN x o3⟫ := w_f8 F h hr hc
  have h40_neg : ⟪x 4 - x 0, wN x o3⟫ < 0 := by
    rw [inner_sub_left]; linarith
  have h0_21 : ⟪F.N 0, x 2 - x 1⟫ = 0 := by
    rw [F.inner_sub 0 2 1, F.zero 0 2 (by decide), F.zero 0 1 (by decide), sub_self]
  have h7_21 : 0 < ⟪F.N 7, x 2 - x 1⟫ := by
    rw [F.inner_sub 7 2 1, F.zero 7 2 (by decide)]
    linarith [F.neg 7 1 (by decide)]
  -- Pick `ε > 0` small enough that `ε * (|⟪F.N 8, x 2 - x 1⟫| + 1) < ⟪F.N 8, wN x o3⟫`
  -- and `ε * (|⟪x 4 - x 0, x 2 - x 1⟫| + 1) < -⟪x 4 - x 0, wN x o3⟫`.
  set a8 := |⟪F.N 8, x 2 - x 1⟫| + 1
  set a4 := |⟪x 4 - x 0, x 2 - x 1⟫| + 1
  set ε := min (⟪F.N 8, wN x o3⟫ / (2 * a8)) ((-⟪x 4 - x 0, wN x o3⟫) / (2 * a4))
  have ha8 : 0 < a8 := by positivity
  have ha4 : 0 < a4 := by positivity
  have hε : 0 < ε := lt_min (div_pos hw8 (by positivity)) (div_pos (neg_pos.2 h40_neg) (by positivity))
  refine hns ⟨wN x o3 + ε • (x 2 - x 1), ?_, ?_, ?_, Or.inl ?_⟩
  · rw [inner_add_right, real_inner_smul_right, h0_21, mul_zero, add_zero]; exact hw0
  · rw [inner_add_right, real_inner_smul_right]
    have hb1 : ε * |⟪F.N 8, x 2 - x 1⟫| < ⟪F.N 8, wN x o3⟫ := by
      have h1 : ε ≤ ⟪F.N 8, wN x o3⟫ / (2 * a8) := min_le_left _ _
      have h2 : ε * a8 ≤ ⟪F.N 8, wN x o3⟫ / 2 := by
        calc ε * a8 ≤ (⟪F.N 8, wN x o3⟫ / (2 * a8)) * a8 := mul_le_mul_of_nonneg_right h1 ha8.le
          _ = ⟪F.N 8, wN x o3⟫ / 2 := by field_simp [ha8.ne']
      nlinarith [abs_nonneg ⟪F.N 8, x 2 - x 1⟫]
    nlinarith [neg_abs_le ⟪F.N 8, x 2 - x 1⟫]
  · rw [inner_add_right, real_inner_smul_right]
    have hb2 : ε * |⟪x 4 - x 0, x 2 - x 1⟫| < -⟪x 4 - x 0, wN x o3⟫ := by
      have h1 : ε ≤ (-⟪x 4 - x 0, wN x o3⟫) / (2 * a4) := min_le_right _ _
      have h2 : ε * a4 ≤ (-⟪x 4 - x 0, wN x o3⟫) / 2 := by
        calc ε * a4 ≤ ((-⟪x 4 - x 0, wN x o3⟫) / (2 * a4)) * a4 := mul_le_mul_of_nonneg_right h1 ha4.le
          _ = (-⟪x 4 - x 0, wN x o3⟫) / 2 := by field_simp [ha4.ne']
      nlinarith [abs_nonneg ⟪x 4 - x 0, x 2 - x 1⟫]
    nlinarith [le_abs_self ⟪x 4 - x 0, x 2 - x 1⟫]
  · rw [inner_add_right, real_inner_smul_right, hw7, zero_add]
    exact mul_pos hε h7_21

/-- **A304 Theorem 2(a):** When `h02` is strict (`⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫`),
`z0 < z4` strictly on `Open8`. -/
theorem z0_lt_z4_of_h02_strict {s t o3 o4 o5 : ℝ}
    (F : S0xFac 9 s0x_S24 x) (h : YCham x s t o3 o4 o5) (hr : Yf x 3 2 = 1) (hc : Yf x 4 2 ≤ 1)
    (hns : ¬ ∃ d1 : ℝ³, ⟪F.N 0, d1⟫ < 0 ∧ 0 < ⟪F.N 8, d1⟫ ∧ ⟪x 4 - x 0, d1⟫ < 0 ∧
        (0 < ⟪F.N 7, d1⟫ ∨ ⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫))
    (h02 : ⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫) :
    ⟪x 0, wN x o3⟫ < ⟪x 4, wN x o3⟫ := by
  have hle := z0_le_z4_of_no_d1 F h hr hc hns
  rcases eq_or_lt_of_le hle with heq | hlt
  · exfalso
    have hw0 : ⟪F.N 0, wN x o3⟫ < 0 := w_f0 F h.po3
    have hw8 : 0 < ⟪F.N 8, wN x o3⟫ := w_f8 F h hr hc
    have hx40 : x 4 - x 0 ≠ 0 := by
      intro h0
      have := F.neg 0 4 (by decide)
      have hsub := F.inner_sub 0 4 0
      rw [h0, inner_zero_right, F.zero 0 0 (by decide)] at hsub
      linarith
    have hnorm : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ :=
      lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_ne_zero.2 hx40))
    set a0 := |⟪F.N 0, x 4 - x 0⟫| + 1
    set a8 := |⟪F.N 8, x 4 - x 0⟫| + 1
    set ε := min ((-⟪F.N 0, wN x o3⟫) / (2 * a0)) (⟪F.N 8, wN x o3⟫ / (2 * a8))
    have ha0 : 0 < a0 := by positivity
    have ha8 : 0 < a8 := by positivity
    have hε : 0 < ε := lt_min (div_pos (neg_pos.2 hw0) (by positivity)) (div_pos hw8 (by positivity))
    refine hns ⟨wN x o3 - ε • (x 4 - x 0), ?_, ?_, ?_, Or.inr h02⟩
    · rw [inner_sub_right, real_inner_smul_right]
      have hb0 : ε * |⟪F.N 0, x 4 - x 0⟫| < -⟪F.N 0, wN x o3⟫ := by
        have h1 : ε ≤ (-⟪F.N 0, wN x o3⟫) / (2 * a0) := min_le_left _ _
        have h2 : ε * a0 ≤ (-⟪F.N 0, wN x o3⟫) / 2 := by
          calc ε * a0 ≤ ((-⟪F.N 0, wN x o3⟫) / (2 * a0)) * a0 := mul_le_mul_of_nonneg_right h1 ha0.le
            _ = (-⟪F.N 0, wN x o3⟫) / 2 := by field_simp [ha0.ne']
        nlinarith [abs_nonneg ⟪F.N 0, x 4 - x 0⟫]
      nlinarith [neg_abs_le ⟪F.N 0, x 4 - x 0⟫]
    · rw [inner_sub_right, real_inner_smul_right]
      have hb8 : ε * |⟪F.N 8, x 4 - x 0⟫| < ⟪F.N 8, wN x o3⟫ := by
        have h1 : ε ≤ ⟪F.N 8, wN x o3⟫ / (2 * a8) := min_le_right _ _
        have h2 : ε * a8 ≤ ⟪F.N 8, wN x o3⟫ / 2 := by
          calc ε * a8 ≤ (⟪F.N 8, wN x o3⟫ / (2 * a8)) * a8 := mul_le_mul_of_nonneg_right h1 ha8.le
            _ = ⟪F.N 8, wN x o3⟫ / 2 := by field_simp [ha8.ne']
        nlinarith [abs_nonneg ⟪F.N 8, x 4 - x 0⟫]
      nlinarith [le_abs_self ⟪F.N 8, x 4 - x 0⟫]
    · rw [inner_sub_right, real_inner_smul_right, inner_sub_left, ← heq, sub_self, zero_sub]
      exact neg_neg_of_pos (mul_pos hε hnorm)
  · exact hlt

/-- **A304 Theorem 2(b):** When `z4 = z0` on `Open8`, `h02` must be an equality and
`x 4 - x 0 = γ • F.N 7` for some `γ > 0`. -/
theorem z4_eq_z0_forces_ray {s t o3 o4 o5 : ℝ}
    (F : S0xFac 9 s0x_S24 x) (h : YCham x s t o3 o4 o5) (hr : Yf x 3 2 = 1) (hc : Yf x 4 2 ≤ 1)
    (h02le : ⟪x 0, x 3 - x 6⟫ ≤ ⟪x 2, x 3 - x 6⟫)
    (hns : ¬ ∃ d1 : ℝ³, ⟪F.N 0, d1⟫ < 0 ∧ 0 < ⟪F.N 8, d1⟫ ∧ ⟪x 4 - x 0, d1⟫ < 0 ∧
        (0 < ⟪F.N 7, d1⟫ ∨ ⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫))
    (heq : ⟪x 4, wN x o3⟫ = ⟪x 0, wN x o3⟫) :
    ⟪x 0, x 3 - x 6⟫ = ⟪x 2, x 3 - x 6⟫ ∧ ∃ γ : ℝ, 0 < γ ∧ x 4 - x 0 = γ • F.N 7 := by
  have hh02 : ⟪x 0, x 3 - x 6⟫ = ⟪x 2, x 3 - x 6⟫ := by
    rcases eq_or_lt_of_le h02le with h1 | h1
    · exact h1
    · exfalso; have := z0_lt_z4_of_h02_strict F h hr hc hns h1; linarith
  refine ⟨hh02, ?_⟩
  by_contra hray
  have hw0 : ⟪F.N 0, wN x o3⟫ < 0 := w_f0 F h.po3
  have hw7 : ⟪F.N 7, wN x o3⟫ = 0 := w_f7 F h hr
  have hw8 : 0 < ⟪F.N 8, wN x o3⟫ := w_f8 F h hr hc
  have hx40 : x 4 - x 0 ≠ 0 := by
    intro h0
    have := F.neg 0 4 (by decide)
    have hsub := F.inner_sub 0 4 0
    rw [h0, inner_zero_right, F.zero 0 0 (by decide)] at hsub
    linarith
  have hN7 : F.N 7 ≠ 0 := by
    intro h0
    have := F.neg 7 1 (by decide)
    have hsub := F.inner_sub 7 2 1
    rw [h0, inner_zero_left, F.zero 7 2 (by decide)] at hsub
    linarith
  have hn7_pos : 0 < ⟪F.N 7, F.N 7⟫ :=
    lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_ne_zero.2 hN7))
  -- Construct `u` with `0 < ⟪F.N 7, u⟫` and `⟪x 4 - x 0, u⟫ < 0`
  have hu_ex : ∃ u : ℝ³, 0 < ⟪F.N 7, u⟫ ∧ ⟪x 4 - x 0, u⟫ < 0 := by
    by_cases hdot : ⟪x 4 - x 0, F.N 7⟫ < 0
    · exact ⟨F.N 7, hn7_pos, hdot⟩
    · push Not at hdot
      set v := ⟪F.N 7, F.N 7⟫ • (x 4 - x 0) - ⟪x 4 - x 0, F.N 7⟫ • F.N 7
      have hv0 : v ≠ 0 := by
        intro hv
        have hmul : ⟪F.N 7, F.N 7⟫ • (x 4 - x 0) = ⟪x 4 - x 0, F.N 7⟫ • F.N 7 := sub_eq_zero.1 hv
        have h40_eq : x 4 - x 0 = (⟪x 4 - x 0, F.N 7⟫ / ⟪F.N 7, F.N 7⟫) • F.N 7 := by
          calc x 4 - x 0 = (⟪F.N 7, F.N 7⟫⁻¹ * ⟪F.N 7, F.N 7⟫) • (x 4 - x 0) := by
                rw [inv_mul_cancel₀ hn7_pos.ne', one_smul]
            _ = ⟪F.N 7, F.N 7⟫⁻¹ • (⟪F.N 7, F.N 7⟫ • (x 4 - x 0)) := by rw [smul_smul]
            _ = ⟪F.N 7, F.N 7⟫⁻¹ • (⟪x 4 - x 0, F.N 7⟫ • F.N 7) := by rw [hmul]
            _ = (⟪x 4 - x 0, F.N 7⟫ / ⟪F.N 7, F.N 7⟫) • F.N 7 := by rw [smul_smul, div_eq_inv_mul]
        have hdot_pos : 0 < ⟪x 4 - x 0, F.N 7⟫ := by
          rcases eq_or_lt_of_le hdot with hz | hp
          · exfalso; rw [← hz, zero_div, zero_smul] at h40_eq; exact hx40 h40_eq
          · exact hp
        exact hray ⟨⟪x 4 - x 0, F.N 7⟫ / ⟪F.N 7, F.N 7⟫, div_pos hdot_pos hn7_pos, h40_eq⟩
      have hv_orth : ⟪F.N 7, v⟫ = 0 := by
        simp only [v, inner_sub_right, real_inner_smul_right, real_inner_comm (F.N 7) (x 4 - x 0)]
        ring
      have hv_dot : 0 < ⟪x 4 - x 0, v⟫ := by
        have hv_norm : 0 < ⟪v, v⟫ :=
          lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_ne_zero.2 hv0))
        have hid : ⟪v, v⟫ = ⟪F.N 7, F.N 7⟫ * ⟪x 4 - x 0, v⟫ := by
          calc ⟪v, v⟫ = ⟪⟪F.N 7, F.N 7⟫ • (x 4 - x 0) - ⟪x 4 - x 0, F.N 7⟫ • F.N 7, v⟫ := rfl
            _ = ⟪F.N 7, F.N 7⟫ * ⟪x 4 - x 0, v⟫ - ⟪x 4 - x 0, F.N 7⟫ * ⟪F.N 7, v⟫ := by
                rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
            _ = ⟪F.N 7, F.N 7⟫ * ⟪x 4 - x 0, v⟫ := by rw [hv_orth, mul_zero, sub_zero]
        rw [hid] at hv_norm
        exact (mul_pos_iff_of_pos_left hn7_pos).1 hv_norm
      set k := (⟪x 4 - x 0, F.N 7⟫ + 1) / ⟪x 4 - x 0, v⟫
      refine ⟨F.N 7 - k • v, ?_, ?_⟩
      · rw [inner_sub_right, real_inner_smul_right, hv_orth, mul_zero, sub_zero]; exact hn7_pos
      · rw [inner_sub_right, real_inner_smul_right]
        have hk : k * ⟪x 4 - x 0, v⟫ = ⟪x 4 - x 0, F.N 7⟫ + 1 := div_mul_cancel₀ _ hv_dot.ne'
        linarith
  obtain ⟨u, hu7, hu40⟩ := hu_ex
  set a0 := |⟪F.N 0, u⟫| + 1
  set a8 := |⟪F.N 8, u⟫| + 1
  set ε := min ((-⟪F.N 0, wN x o3⟫) / (2 * a0)) (⟪F.N 8, wN x o3⟫ / (2 * a8))
  have ha0 : 0 < a0 := by positivity
  have ha8 : 0 < a8 := by positivity
  have hε : 0 < ε := lt_min (div_pos (neg_pos.2 hw0) (by positivity)) (div_pos hw8 (by positivity))
  refine hns ⟨wN x o3 + ε • u, ?_, ?_, ?_, Or.inl ?_⟩
  · rw [inner_add_right, real_inner_smul_right]
    have hb0 : ε * |⟪F.N 0, u⟫| < -⟪F.N 0, wN x o3⟫ := by
      have h1 : ε ≤ (-⟪F.N 0, wN x o3⟫) / (2 * a0) := min_le_left _ _
      have h2 : ε * a0 ≤ (-⟪F.N 0, wN x o3⟫) / 2 := by
        calc ε * a0 ≤ ((-⟪F.N 0, wN x o3⟫) / (2 * a0)) * a0 := mul_le_mul_of_nonneg_right h1 ha0.le
          _ = (-⟪F.N 0, wN x o3⟫) / 2 := by field_simp [ha0.ne']
      nlinarith [abs_nonneg ⟪F.N 0, u⟫]
    nlinarith [le_abs_self ⟪F.N 0, u⟫]
  · rw [inner_add_right, real_inner_smul_right]
    have hb8 : ε * |⟪F.N 8, u⟫| < ⟪F.N 8, wN x o3⟫ := by
      have h1 : ε ≤ ⟪F.N 8, wN x o3⟫ / (2 * a8) := min_le_right _ _
      have h2 : ε * a8 ≤ ⟪F.N 8, wN x o3⟫ / 2 := by
        calc ε * a8 ≤ (⟪F.N 8, wN x o3⟫ / (2 * a8)) * a8 := mul_le_mul_of_nonneg_right h1 ha8.le
          _ = ⟪F.N 8, wN x o3⟫ / 2 := by field_simp [ha8.ne']
      nlinarith [abs_nonneg ⟪F.N 8, u⟫]
    nlinarith [neg_abs_le ⟪F.N 8, u⟫]
  · rw [inner_add_right, real_inner_smul_right, inner_sub_left, heq, sub_self, zero_add]
    exact mul_neg_of_pos_of_neg hε hu40
  · rw [inner_add_right, real_inner_smul_right, hw7, zero_add]
    exact mul_pos hε hu7

/-- **A304 §2 (`f3 = 0` absorption):** when `⟪F.N 3, wN x o3⟫ = 0`, explicit tilts close
`Gen.LexAny F` unless `F1a ∨ F1b ∨ F2`. -/
theorem f3_zero_absorb {s t o3 o4 o5 : ℝ}
    (F : S0xFac 9 s0x_S24 x) (h : YCham x s t o3 o4 o5) (hr : Yf x 3 2 = 1)
    (hq : 1 < Yf x 3 1) (hc : Yf x 4 2 ≤ 1)
    (hz4 : ⟪x 0, wN x o3⟫ < ⟪x 4, wN x o3⟫)
    (hf3 : ⟪F.N 3, wN x o3⟫ = 0)
    (hnotF : ¬ (F1a x o3 ∨ F1b x o3)) (hnot2 : ¬ F2 x o3) :
    Gen.LexAny F := by
  have f0 := w_f0 F h.po3
  have f2 := w_f2 F h
  have f4 := w_f4 F h.po3
  have f5 := w_f5 (o3 := o3) F
  have f6 := w_f6 F h hr hq
  have f7 := w_f7 F h hr
  have f8 := w_f8 F h hr hc
  have f1 := w_f1 (o3 := o3) F
  have ho3 := h.po3.ne'
  have hn12 : ⟪F.N 1, x 2 - x 1⟫ < 0 := by
    rw [F.inner_sub 1 2 1, F.zero 1 1 (by decide), sub_zero]; exact F.neg 1 2 (by decide)
  have hn10 : ⟪F.N 1, x 0 - x 1⟫ = 0 := by
    rw [F.inner_sub 1 0 1, F.zero 1 0 (by decide), F.zero 1 1 (by decide), sub_self]
  have hn16 : ⟪F.N 1, x 6 - x 1⟫ = 0 := by
    rw [F.inner_sub 1 6 1, F.zero 1 6 (by decide), F.zero 1 1 (by decide), sub_self]
  have hn72 : ⟪F.N 7, x 2 - x 1⟫ = -F.f 7 (x 1) := by
    rw [F.inner_sub 7 2 1, F.zero 7 2 (by decide)]; ring
  have hn76 : ⟪F.N 7, x 6 - x 1⟫ = -F.f 7 (x 1) := by
    rw [F.inner_sub 7 6 1, F.zero 7 6 (by decide)]; ring
  have hn71 : 0 < -F.f 7 (x 1) := by linarith [F.neg 7 1 (by decide)]
  have hn70 : ⟪F.N 7, x 0 - x 1⟫ = -o3 * (-F.f 7 (x 1)) := by
    have h7 := w_f7 F h hr
    have hw : wN x o3 = (x 0 - x 1) + o3 • (x 6 - x 1) := rfl
    rw [hw, inner_add_right, real_inner_smul_right, hn76] at h7
    linarith
  have hn30 : 0 < ⟪F.N 3, x 0 - x 1⟫ := by
    rw [F.inner_sub 3 0 1, F.zero 3 0 (by decide)]; linarith [F.neg 3 1 (by decide)]
  have hn36 : ⟪F.N 3, x 6 - x 1⟫ = -(1 / o3) * ⟪F.N 3, x 0 - x 1⟫ := by
    have hw : wN x o3 = (x 0 - x 1) + o3 • (x 6 - x 1) := rfl
    rw [hw, inner_add_right, real_inner_smul_right] at hf3
    field_simp [h.po3.ne']; linarith
  by_cases hsum : 0 ≤ ⟪F.N 3, x 2 - x 1⟫ + (1 / o3) * ⟪F.N 3, x 0 - x 1⟫
  · -- Tilt `d = (2 / o3) • (x 0 - x 1) + (x 2 - x 1)`: `N1 < 0`, `N7 < 0`, `N3 > 0`
    set d := (2 / o3) • (x 0 - x 1) + (x 2 - x 1)
    have hd1 : ⟪F.N 1, d⟫ < 0 := by
      rw [inner_add_right, real_inner_smul_right, hn10, mul_zero, zero_add]; exact hn12
    have hd7 : ⟪F.N 7, d⟫ < 0 := by
      rw [inner_add_right, real_inner_smul_right, hn70, hn72]
      have hid : 2 / o3 * (-o3 * -F.f 7 (x 1)) + -F.f 7 (x 1) = -(-F.f 7 (x 1)) := by
        field_simp [ho3]; ring
      rw [hid]; linarith
    have hd3 : 0 < ⟪F.N 3, d⟫ := by
      rw [inner_add_right, real_inner_smul_right]
      have : 2 / o3 * ⟪F.N 3, x 0 - x 1⟫ + ⟪F.N 3, x 2 - x 1⟫ =
          (⟪F.N 3, x 2 - x 1⟫ + (1 / o3) * ⟪F.N 3, x 0 - x 1⟫) + (1 / o3) * ⟪F.N 3, x 0 - x 1⟫ := by ring
      rw [this]
      exact add_pos_of_nonneg_of_pos hsum (mul_pos (one_div_pos.2 h.po3) hn30)
    have hnot1 : ¬ (F1a x o3 ∨ F1b x o3) := hnotF
    have hnotA : ¬ F1a x o3 := fun ha => hnot1 (Or.inl ha)
    have hnotB : ¬ F1b x o3 := fun hb => hnot1 (Or.inr hb)
    have hCA : Minimality.GenQuad.LexClause (x 0) (x 3) (x 5) (x 6) (wN x o3) d 0 := by
      by_contra hnc
      apply hnotA
      simp only [F1a]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hlt <;> push Not at hlt
      · exact hnc (Or.inl (Or.inl (sub_pos.2 hlt)))
      · exact hnc (Or.inr (Or.inl (Or.inl (sub_pos.2 hlt))))
      · exact hnc (Or.inr (Or.inr (Or.inl (Or.inl (sub_pos.2 hlt)))))
      · exact hnc (Or.inr (Or.inr (Or.inr (Or.inl (sub_pos.2 hlt)))))
    have hCB : Minimality.GenQuad.LexClause (x 5) (x 6) (x 0) (x 3) (wN x o3) d 0 := by
      by_contra hnc
      apply hnotB
      simp only [F1b]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hlt <;> push Not at hlt
      · exact hnc (Or.inl (Or.inl (sub_pos.2 hlt)))
      · exact hnc (Or.inr (Or.inl (Or.inl (sub_pos.2 hlt))))
      · exact hnc (Or.inr (Or.inr (Or.inl (Or.inl (sub_pos.2 hlt)))))
      · exact hnc (Or.inr (Or.inr (Or.inr (Or.inl (sub_pos.2 hlt)))))
    exact closeW_k4 F c0536_inj cyc0536 (wN x o3) d 0
      (fun k hk => by
        fin_cases k <;> simp at hk ⊢
        · exact Or.inr ⟨hf3, Or.inl hd3⟩
        · exact Or.inl f4
        · exact Or.inl f8)
      (fun k hk => by
        fin_cases k <;> simp at hk ⊢
        · exact Or.inl (neg_pos.2 f0)
        · exact Or.inr ⟨neg_eq_zero.2 f1, Or.inl (neg_pos.2 hd1)⟩
        · exact Or.inl (neg_pos.2 f2)
        · exact Or.inl (neg_pos.2 f5)
        · exact Or.inl (neg_pos.2 f6)
        · exact Or.inr ⟨neg_eq_zero.2 f7, Or.inl (neg_pos.2 hd7)⟩)
      (by simpa [c0536] using hCB) (by simpa [c0536] using hCA)
  · push Not at hsum
    set gap := -(⟪F.N 3, x 2 - x 1⟫ + (1 / o3) * ⟪F.N 3, x 0 - x 1⟫)
    have hgap : 0 < gap := neg_pos.2 hsum
    set ε := gap / (2 * ((1 / o3) * ⟪F.N 3, x 0 - x 1⟫))
    have hε : 0 < ε := div_pos hgap (mul_pos (by norm_num) (mul_pos (one_div_pos.2 h.po3) hn30))
    set d := (-1 / o3) • (x 0 - x 1) + (x 2 - x 1) + (-2 - ε) • (x 6 - x 1)
    have hd1 : ⟪F.N 1, d⟫ < 0 := by
      simp only [d, inner_add_right, real_inner_smul_right, hn10, hn16, mul_zero, zero_add, add_zero]
      exact hn12
    have hd7 : ⟪F.N 7, d⟫ < 0 := by
      simp only [d, inner_add_right, real_inner_smul_right, hn70, hn72, hn76]
      have hid : (-1 / o3) * (-o3 * -F.f 7 (x 1)) + -F.f 7 (x 1) + (-2 - ε) * -F.f 7 (x 1) =
          -(ε * (-F.f 7 (x 1))) := by
        field_simp [ho3]; ring
      rw [hid]; exact neg_neg_of_pos (mul_pos hε hn71)
    have hd3 : ⟪F.N 3, d⟫ < 0 := by
      simp only [d, inner_add_right, real_inner_smul_right, hn36]
      have hid : (-1 / o3) * ⟪F.N 3, x 0 - x 1⟫ + ⟪F.N 3, x 2 - x 1⟫ +
          (-2 - ε) * (-(1 / o3) * ⟪F.N 3, x 0 - x 1⟫) =
          -gap + ε * ((1 / o3) * ⟪F.N 3, x 0 - x 1⟫) := by
        unfold gap; ring
      rw [hid]
      have hhalf : ε * ((1 / o3) * ⟪F.N 3, x 0 - x 1⟫) = gap / 2 := by
        unfold ε
        have hpos' : 0 < (1 / o3) * ⟪F.N 3, x 0 - x 1⟫ := mul_pos (one_div_pos.2 h.po3) hn30
        field_simp [hpos'.ne']
      linarith
    have hA4 : Minimality.GenQuad.LexClause (x 4) (x 6) (x 0) (x 3) (wN x o3) d 0 :=
      Or.inl (Or.inl (sub_pos.2 hz4))
    have hC2 : Minimality.GenQuad.LexClause (x 0) (x 3) (x 4) (x 6) (wN x o3) d 0 := by
      by_contra hnc
      apply hnot2
      simp only [F2]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hlt <;> push Not at hlt
      · exact hnc (Or.inl (Or.inl (sub_pos.2 hlt)))
      · exact hnc (Or.inr (Or.inl (Or.inl (sub_pos.2 hlt))))
      · exact hnc (Or.inr (Or.inr (Or.inl (Or.inl (sub_pos.2 hlt)))))
      · exact hnc (Or.inr (Or.inr (Or.inr (Or.inl (sub_pos.2 hlt)))))
    exact closeW_k4 F c0436_inj cyc0436 (wN x o3) d 0
      (fun k hk => by
        fin_cases k <;> simp at hk ⊢
        · exact Or.inl f4
        · exact Or.inl f8)
      (fun k hk => by
        fin_cases k <;> simp at hk ⊢
        · exact Or.inl (neg_pos.2 f0)
        · exact Or.inr ⟨neg_eq_zero.2 f1, Or.inl (neg_pos.2 hd1)⟩
        · exact Or.inl (neg_pos.2 f2)
        · exact Or.inr ⟨neg_eq_zero.2 hf3, Or.inl (neg_pos.2 hd3)⟩
        · exact Or.inl (neg_pos.2 f5)
        · exact Or.inl (neg_pos.2 f6)
        · exact Or.inr ⟨neg_eq_zero.2 f7, Or.inl (neg_pos.2 hd7)⟩)
      (by simpa [c0436] using hA4) (by simpa [c0436] using hC2)

/-- `TailFacetTieW63Open9` narrowed to `(F1a ∨ F1b ∨ F2)` (with `0 ≤ f3` / `f3 ≤ 0`) or the codimension-3 ray. -/
def TailFacetTieW63Open10 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x →
    ⟪F.N 0, x 3 - x 6⟫ = 0 →
    ⟪x 0, x 3 - x 6⟫ = ⟪x 4, x 3 - x 6⟫ → ⟪x 1, x 3 - x 6⟫ ≤ ⟪x 0, x 3 - x 6⟫ →
    ⟪x 0, x 3 - x 6⟫ ≤ ⟪x 2, x 3 - x 6⟫ →
    (¬ ∃ d1 : ℝ³, ⟪F.N 0, d1⟫ < 0 ∧ 0 < ⟪F.N 8, d1⟫ ∧ ⟪x 4 - x 0, d1⟫ < 0 ∧
        (0 < ⟪F.N 7, d1⟫ ∨ ⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫)) →
    F.f 0 (x 6) ≤ F.f 0 (x 4) →
    ((0 ≤ ⟪F.N 3, wN x (omega3 x)⟫ ∧ (F1a x (omega3 x) ∨ F1b x (omega3 x))) ∨
      (⟪F.N 3, wN x (omega3 x)⟫ ≤ 0 ∧ F2 x (omega3 x)) ∨
      (⟪x 4, wN x (omega3 x)⟫ = ⟪x 0, wN x (omega3 x)⟫ ∧
        ⟪x 0, x 3 - x 6⟫ = ⟪x 2, x 3 - x 6⟫ ∧ ∃ γ : ℝ, 0 < γ ∧ x 4 - x 0 = γ • F.N 7)) →
      IsRupert (univ.image x)

theorem W63Open9_of10 (h10 : TailFacetTieW63Open10) : TailFacetTieW63Open9 := by
  intro x F s t hdom hT h0 h04 h10_ h02 hns hX hex
  have C := tailCtx_of hdom hT
  have C24 := chamber24_of_hole hdom
  have hr : Yf x 3 2 = 1 := by
    have ev := TailR0Cells.fac_eval_Yf F 0 3
    rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at ev
    have h36 : F.f 0 (x 3) = F.f 0 (x 6) := by
      have := F.inner_sub 0 3 6; linarith
    have hmul : (Yf x 3 2 - 1) * F.f 0 (x 6) = 0 := by linear_combination h36 - ev
    exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_right (F.neg 0 6 (by decide)).ne)
  have hc : Yf x 4 2 ≤ 1 := by
    have ev := TailR0Cells.fac_eval_Yf F 0 4
    rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at ev
    have hn6 : 0 < -F.f 0 (x 6) := by linarith [F.neg 0 6 (by decide)]
    have hle : (1 - Yf x 4 2) * (-F.f 0 (x 6)) ≥ 0 := by nlinarith
    by_contra hcon; push Not at hcon
    nlinarith [mul_neg_of_neg_of_pos (sub_neg.2 hcon) hn6]
  have hz4_le : ⟪x 0, wN x (omega3 x)⟫ ≤ ⟪x 4, wN x (omega3 x)⟫ :=
    z0_le_z4_of_no_d1 F C24.cham hr hc hns
  rcases hex with (⟨hf3, hF1⟩ | hf3 | ⟨hf3, hF2⟩) | hz4
  · exact h10 x F s t hdom hT h0 h04 h10_ h02 hns hX (Or.inl ⟨hf3.le, hF1⟩)
  · by_cases hz4_eq : ⟪x 4, wN x (omega3 x)⟫ = ⟪x 0, wN x (omega3 x)⟫
    · obtain ⟨hh02, hray⟩ := z4_eq_z0_forces_ray F C24.cham hr hc h02 hns hz4_eq
      exact h10 x F s t hdom hT h0 h04 h10_ h02 hns hX (Or.inr (Or.inr ⟨hz4_eq, hh02, hray⟩))
    · have hz4_lt : ⟪x 0, wN x (omega3 x)⟫ < ⟪x 4, wN x (omega3 x)⟫ :=
        lt_of_le_of_ne hz4_le (Ne.symm hz4_eq)
      by_cases hF1 : F1a x (omega3 x) ∨ F1b x (omega3 x)
      · exact h10 x F s t hdom hT h0 h04 h10_ h02 hns hX (Or.inl ⟨hf3.ge, hF1⟩)
      · by_cases hF2 : F2 x (omega3 x)
        · exact h10 x F s t hdom hT h0 h04 h10_ h02 hns hX (Or.inr (Or.inl ⟨hf3.le, hF2⟩))
        · exact T24.EM.isRupert_of_lexAny F (f3_zero_absorb F C24.cham hr C.hq1 hc hz4_lt hf3 hF1 hF2)
  · exact h10 x F s t hdom hT h0 h04 h10_ h02 hns hX (Or.inr (Or.inl ⟨hf3.le, hF2⟩))
  · have heq : ⟪x 4, wN x (omega3 x)⟫ = ⟪x 0, wN x (omega3 x)⟫ := le_antisymm hz4 hz4_le
    obtain ⟨hh02, hray⟩ := z4_eq_z0_forces_ray F C24.cham hr hc h02 hns heq
    exact h10 x F s t hdom hT h0 h04 h10_ h02 hns hX (Or.inr (Or.inr ⟨heq, hh02, hray⟩))

end Minimality.TailFacetTieN17d
