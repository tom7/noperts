module

public import Minimality.Type29.WallK1

/-!
# Type 29: scalar lemmas shared by `WallK1Wrap` and its P3 replay

`(29)` from `(28)` and the bootstrap `(30)`, stated over plain reals. Both
`Type29.WallK1Wrap` and `Type29P3WallK1Wrap` import this, so neither needs the other.
-/

@[expose] public section

set_option autoImplicit false
open Minimality.H29.WallK1

namespace Minimality.H29.WallK1Wrap

/-- Derives `(29)` from `(28)` (`A198` §2b): minimizes over `b1 ∈ [0, Δ]` by log-concavity,
    rules out `b1 = Δ`, and weakens `Δ → 1` at `b1 = 0`. -/
private lemma k1_eq29_of_eq28 {ε k R Δ b1 cA cL cR : ℝ}
    (hε_pos : 0 < ε) (hε_lt01 : ε < (1 : ℝ) / 10) (hk : 1 ≤ k)
    (hR : 1 < R) (hΔ_pos : 0 < Δ) (hΔ_lt1 : Δ < 1)
    (hb0 : 0 ≤ b1) (hbΔ : b1 ≤ Δ)
    (hR_lb : 1 + (Δ - b1) / k ≤ R)
    (hcA : 0 < cA) (hcL : 0 < cL) (hcR : 0 < cR) (hcR_le : cR ≤ 1 + 1 / k)
    (hcAL_lb : (8 : ℝ) / 10 < cA * cL)
    (h28 : 4 * R * (R + ε) ^ 2 * (ε + b1) * cA * cL ≤ (1 + ε) * (Δ + ε) * (Δ + 2 * ε) ^ 2) :
    4 * cA * cL * ε * cR * (cR + ε) ^ 2 ≤ (1 + ε) ^ 2 * (1 + 2 * ε) ^ 2 := by
  have hk_pos : 0 < k := by linarith only [hk]
  have hmin2 : min ((1 + Δ / k) * (1 + ε + Δ / k) ^ 2 * ε) ((1 + ε) ^ 2 * (Δ + ε)) ≤
      R * (R + ε) ^ 2 * (ε + b1) := by
    have ht0 : 0 ≤ b1 / Δ := div_nonneg hb0 hΔ_pos.le
    have ht1 : 0 ≤ 1 - b1 / Δ := by
      have : b1 / Δ ≤ 1 := (div_le_one hΔ_pos).mpr hbΔ; linarith only [this]
    have hlog : ∀ x y : ℝ, 0 < x → 0 < y →
        (1 - b1 / Δ) * Real.log x + (b1 / Δ) * Real.log y ≤
          Real.log ((1 - b1 / Δ) * x + (b1 / Δ) * y) := by
      intro x y hx hy
      set m := (1 - b1 / Δ) * x + (b1 / Δ) * y
      have hm : 0 < m := by
        have hpos : 0 < (1 - b1 / Δ) * x + (b1 / Δ) * y := by
          rcases eq_or_lt_of_le ht0 with h0 | hp
          · rw [← h0]; linarith only [hx]
          · nlinarith only [hp, ht1, hx, hy]
        exact hpos
      have h1 := Real.log_le_sub_one_of_pos (div_pos hx hm)
      have h2 := Real.log_le_sub_one_of_pos (div_pos hy hm)
      rw [Real.log_div hx.ne' hm.ne'] at h1
      rw [Real.log_div hy.ne' hm.ne'] at h2
      have hsum : (1 - b1 / Δ) * (x / m - 1) + (b1 / Δ) * (y / m - 1) = 0 := by
        calc (1 - b1 / Δ) * (x / m - 1) + (b1 / Δ) * (y / m - 1)
            = ((1 - b1 / Δ) * x + (b1 / Δ) * y) / m - 1 := by ring
          _ = m / m - 1 := rfl
          _ = 0 := by rw [div_self hm.ne', sub_self]
      nlinarith only [h1, h2, hsum, ht0, ht1]
    set f1 := 1 + (Δ - b1) / k
    set f2 := 1 + ε + (Δ - b1) / k
    set f3 := ε + b1
    have hf1_0 : 0 < 1 + Δ / k := by positivity
    have hf2_0 : 0 < 1 + ε + Δ / k := by positivity
    have hf1_Δ : (0 : ℝ) < 1 := by norm_num
    have hf2_Δ : 0 < 1 + ε := by linarith only [hε_pos]
    have hf3_Δ : 0 < ε + Δ := by linarith only [hε_pos, hΔ_pos]
    have hlin1 : f1 = (1 - b1 / Δ) * (1 + Δ / k) + (b1 / Δ) * 1 := by
      dsimp only [f1]; field_simp [hΔ_pos.ne', hk_pos.ne']; ring
    have hlin2 : f2 = (1 - b1 / Δ) * (1 + ε + Δ / k) + (b1 / Δ) * (1 + ε) := by
      dsimp only [f2]; field_simp [hΔ_pos.ne', hk_pos.ne']; ring
    have hlin3 : f3 = (1 - b1 / Δ) * ε + (b1 / Δ) * (ε + Δ) := by
      dsimp only [f3]; field_simp [hΔ_pos.ne']; ring
    have hf1_p : 0 < f1 := by
      dsimp only [f1]; have : 0 ≤ (Δ - b1) / k := div_nonneg (by linarith only [hbΔ]) hk_pos.le; linarith only [this]
    have hf2_p : 0 < f2 := by
      dsimp only [f2]; have : 0 ≤ (Δ - b1) / k := div_nonneg (by linarith only [hbΔ]) hk_pos.le; linarith only [this, hε_pos]
    have hf3_p : 0 < f3 := by dsimp only [f3]; linarith only [hε_pos, hb0]
    have hl1 := hlog _ _ hf1_0 hf1_Δ; rw [← hlin1, Real.log_one, mul_zero, add_zero] at hl1
    have hl2 := hlog _ _ hf2_0 hf2_Δ; rw [← hlin2] at hl2
    have hl3 := hlog _ _ hε_pos hf3_Δ; rw [← hlin3] at hl3
    have hA : 0 < (1 + Δ / k) * (1 + ε + Δ / k) ^ 2 * ε := by positivity
    have hB : 0 < (1 + ε) ^ 2 * (Δ + ε) := by positivity
    have hC : 0 < f1 * f2 ^ 2 * f3 := by positivity
    have hsum : (1 - b1 / Δ) * Real.log ((1 + Δ / k) * (1 + ε + Δ / k) ^ 2 * ε) +
        (b1 / Δ) * Real.log ((1 + ε) ^ 2 * (Δ + ε)) ≤ Real.log (f1 * f2 ^ 2 * f3) := by
      rw [Real.log_mul (mul_pos hf1_0 (sq_pos_of_pos hf2_0)).ne' hε_pos.ne',
          Real.log_mul hf1_0.ne' (sq_pos_of_pos hf2_0).ne', Real.log_pow,
          Real.log_mul (sq_pos_of_pos hf2_Δ).ne' (by linarith only [hε_pos, hΔ_pos] : Δ + ε ≠ 0),
          Real.log_pow,
          Real.log_mul (mul_pos hf1_p (sq_pos_of_pos hf2_p)).ne' hf3_p.ne',
          Real.log_mul hf1_p.ne' (sq_pos_of_pos hf2_p).ne', Real.log_pow,
          show Δ + ε = ε + Δ by ring]
      norm_num; linarith only [hl1, hl2, hl3]
    have hmin_log : Real.log (min ((1 + Δ / k) * (1 + ε + Δ / k) ^ 2 * ε) ((1 + ε) ^ 2 * (Δ + ε))) ≤
        Real.log (f1 * f2 ^ 2 * f3) := by
      have hm1 := Real.log_le_log (lt_min hA hB) (min_le_left _ _)
      have hm2 := Real.log_le_log (lt_min hA hB) (min_le_right _ _)
      nlinarith only [hm1, hm2, ht0, ht1, hsum]
    have hle := (Real.log_le_log_iff (lt_min hA hB) hC).mp hmin_log
    have hup : f1 * f2 ^ 2 * f3 ≤ R * (R + ε) ^ 2 * (ε + b1) := by
      have hsq : f2 ^ 2 ≤ (R + ε) ^ 2 := pow_le_pow_left₀ hf2_p.le (by dsimp only [f2]; linarith only [hR_lb]) 2
      have h12 := mul_le_mul hR_lb hsq (sq_nonneg f2) (by linarith only [hR])
      exact mul_le_mul_of_nonneg_right h12 (by linarith only [hε_pos, hb0])
    exact hle.trans hup
  rcases le_total ((1 + Δ / k) * (1 + ε + Δ / k) ^ 2 * ε) ((1 + ε) ^ 2 * (Δ + ε)) with hlo | hhi
  · have h0 : 4 * (1 + Δ / k) * (1 + ε + Δ / k) ^ 2 * ε * cA * cL ≤
        (1 + ε) * (Δ + ε) * (Δ + 2 * ε) ^ 2 := by
      rw [min_eq_left hlo] at hmin2
      have := mul_le_mul_of_nonneg_right hmin2 (show 0 ≤ 4 * cA * cL by positivity)
      linarith only [this, h28]
    have hq1 : cR / (1 + ε) ≤ (1 + Δ / k) / (Δ + ε) := by
      have h1 : (1 + 1 / k) / (1 + ε) ≤ (1 + Δ / k) / (Δ + ε) := by
        rw [div_le_div_iff₀ (by linarith only [hε_pos]) (by linarith only [hε_pos, hΔ_pos])]
        have hid : (1 + Δ / k) * (1 + ε) - (1 + 1 / k) * (Δ + ε) = (1 - Δ) * (1 - ε / k) := by
          field_simp [hk_pos.ne']; ring
        have hεk : ε / k ≤ 1 := (div_le_one hk_pos).mpr (by linarith only [hε_lt01, hk])
        have hnn : 0 ≤ (1 - Δ) * (1 - ε / k) := mul_nonneg (by linarith only [hΔ_lt1]) (by linarith only [hεk])
        linarith only [hid, hnn]
      exact (div_le_div_of_nonneg_right hcR_le (by linarith only [hε_pos])).trans h1
    have hq2 : (cR + ε) / (1 + 2 * ε) ≤ (1 + ε + Δ / k) / (Δ + 2 * ε) := by
      have h1 : (1 + 1 / k + ε) / (1 + 2 * ε) ≤ (1 + ε + Δ / k) / (Δ + 2 * ε) := by
        rw [div_le_div_iff₀ (by linarith only [hε_pos]) (by linarith only [hε_pos, hΔ_pos])]
        have hid : (1 + ε + Δ / k) * (1 + 2 * ε) - (1 + 1 / k + ε) * (Δ + 2 * ε) =
            (1 - Δ) * (1 + ε - 2 * ε / k) := by
          field_simp [hk_pos.ne']; ring
        have hεk : 2 * ε / k ≤ 1 := (div_le_one hk_pos).mpr (by linarith only [hε_lt01, hk])
        have hnn : 0 ≤ (1 - Δ) * (1 + ε - 2 * ε / k) := mul_nonneg (by linarith only [hΔ_lt1]) (by linarith only [hεk, hε_pos])
        linarith only [hid, hnn]
      exact (div_le_div_of_nonneg_right (by linarith only [hcR_le]) (by linarith only [hε_pos])).trans h1
    have hq2_sq : ((cR + ε) / (1 + 2 * ε)) ^ 2 ≤ ((1 + ε + Δ / k) / (Δ + 2 * ε)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hq2 2
    have hprod_q := mul_le_mul hq1 hq2_sq (by positivity) (by positivity)
    have h0_div : 4 * cA * cL * ε * ((1 + Δ / k) / (Δ + ε)) * ((1 + ε + Δ / k) / (Δ + 2 * ε)) ^ 2 ≤
        1 + ε := by
      have hd : 0 < (Δ + ε) * (Δ + 2 * ε) ^ 2 := by positivity
      have hLHS : 4 * cA * cL * ε * ((1 + Δ / k) / (Δ + ε)) * ((1 + ε + Δ / k) / (Δ + 2 * ε)) ^ 2 =
          4 * (1 + Δ / k) * (1 + ε + Δ / k) ^ 2 * ε * cA * cL / ((Δ + ε) * (Δ + 2 * ε) ^ 2) := by
        have hd1 : Δ + ε ≠ 0 := by linarith only [hε_pos, hΔ_pos]
        have hd2 : Δ + 2 * ε ≠ 0 := by linarith only [hε_pos, hΔ_pos]
        field_simp [hd1, hd2]
      rw [hLHS, div_le_iff₀ hd]; linarith only [h0]
    have hfin : 4 * cA * cL * ε * (cR / (1 + ε)) * ((cR + ε) / (1 + 2 * ε)) ^ 2 ≤ 1 + ε := by
      have := mul_le_mul_of_nonneg_left hprod_q (show 0 ≤ 4 * cA * cL * ε by positivity)
      linarith only [this, h0_div]
    have hden_pos : 0 < (1 + ε) * (1 + 2 * ε) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hfin hden_pos.le
    have hL : 4 * cA * cL * ε * (cR / (1 + ε)) * ((cR + ε) / (1 + 2 * ε)) ^ 2 * ((1 + ε) * (1 + 2 * ε) ^ 2) =
        4 * cA * cL * ε * cR * (cR + ε) ^ 2 := by
      field_simp [(by linarith only [hε_pos] : 1 + ε ≠ 0), (by linarith only [hε_pos] : 1 + 2 * ε ≠ 0)]
    have hR' : (1 + ε) * ((1 + ε) * (1 + 2 * ε) ^ 2) = (1 + ε) ^ 2 * (1 + 2 * ε) ^ 2 := by ring
    linarith only [hmul, hL, hR']
  · rw [min_eq_right hhi] at hmin2
    have h1 : 4 * (1 + ε) ^ 2 * (Δ + ε) * cA * cL ≤ (1 + ε) * (Δ + ε) * (Δ + 2 * ε) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hmin2 (show 0 ≤ 4 * cA * cL by positivity)
      linarith only [this, h28]
    have hfac : 0 < (1 + ε) * (Δ + ε) := by positivity
    have h2 : 4 * (1 + ε) * cA * cL ≤ (Δ + 2 * ε) ^ 2 := by
      have hmul : (1 + ε) * (Δ + ε) * (4 * (1 + ε) * cA * cL) ≤
          (1 + ε) * (Δ + ε) * ((Δ + 2 * ε) ^ 2) := by linarith only [h1]
      exact le_of_mul_le_mul_left hmul hfac
    have h3 : (Δ + 2 * ε) ^ 2 < ((12 : ℝ) / 10) ^ 2 := by nlinarith only [hΔ_lt1, hε_lt01, hΔ_pos, hε_pos]
    nlinarith only [h2, h3, hcAL_lb, hε_pos]

/-- Pure-scalar bootstrap `(30)` (`A198` §2b): extracted from `wallK1_of` so no `NF29`/`Euc(3)`
    context slows down `nlinarith`. -/
lemma k1_boot_band {a h ε R k Δ b1 f δ J : ℝ}
    (ha_pos : 0 < a) (ha_lt28 : a < 28) (hh_pos : 0 < h)
    (hε_pos : 0 < ε) (hε_lt01 : ε < (1 : ℝ) / 10)
    (hR_lb : 1 < R) (hk_ge : 1 ≤ k) (hΔ_pos : 0 < Δ) (hΔ_lt1 : Δ < 1)
    (hb1_nn : 0 ≤ b1) (hb1_le_Δ : b1 ≤ Δ) (hR_ge_db : 1 + (Δ - b1) / k ≤ R)
    (hf_pos : 0 < f) (hf_le_ε : f ≤ ε) (hJ_pos : 0 < J) (hJ_le_w : J ≤ 1 / a)
    (hJ_R : J ≤ (1 - 1 / R) * (1 / a))
    (hR_eq : a * ε = h * (R + ε)) (hAK' : a * (k - 1) < k * (1 - h))
    (h27 : (1 - ε) / (1 + ε) < a * ε)
    (hδ_le : δ ≤ h * ε * (1 - 1 / R))
    (h1δ_ae : (1 - δ) * (R + ε) ≤ a * ε * (1 + f) * R)
    (h28_raw : ∀ cA cL : ℝ, 0 < cA → cA ≤ 1 - J / (1 + f) →
      0 < cL → cL ≤ 1 - (k - 1) * ε / k →
        4 * R * (R + ε) ^ 2 * (ε + b1) * cA * cL ≤ (1 + ε) * (Δ + ε) * (Δ + 2 * ε) ^ 2) :
    (326 : ℝ) / 10000 < ε ∧ ε < (42 : ℝ) / 1000 ∧ (224 : ℝ) / 10 < a ∧
      R < (22 : ℝ) / 10 ∧ k < (1031 : ℝ) / 1000 := by
  have hR_pos : 0 < R := by linarith only [hR_lb]
  have hk_pos : 0 < k := by linarith only [hk_ge]
  have hJ_le_1a : J / (1 + f) ≤ 1 / a :=
    (div_le_self hJ_pos.le (by linarith only [hf_pos])).trans hJ_le_w
  have h28_29 : ∀ cA cL cR : ℝ, 0 < cA → cA ≤ 1 - 1 / a →
      0 < cL → cL ≤ 1 - (k - 1) * ε / k →
      0 < cR → cR ≤ 1 + 1 / k →
      (8 : ℝ) / 10 < cA * cL →
        4 * cA * cL * ε * cR * (cR + ε) ^ 2 ≤ (1 + ε) ^ 2 * (1 + 2 * ε) ^ 2 := by
    intro cA cL cR hcA hcA_le hcL hcL_le hcR hcR_le hcAL
    exact k1_eq29_of_eq28 hε_pos hε_lt01 hk_ge hR_lb hΔ_pos hΔ_lt1 hb1_nn hb1_le_Δ hR_ge_db
      hcA hcL hcR hcR_le hcAL (h28_raw cA cL hcA (hcA_le.trans (by linarith only [hJ_le_1a])) hcL hcL_le)
  have ha1 : (818 : ℝ) / 100 < a := by
    have h1 : (9 : ℝ) / 11 < (1 - ε) / (1 + ε) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith only [hε_pos])]; linarith only [hε_lt01]
    have h2 : (9 : ℝ) / 11 < a * ε := h1.trans h27
    nlinarith only [h2, hε_lt01, ha_pos]
  have hk1 : k < (114 : ℝ) / 100 := by
    have h1 : a * (k - 1) < k := hAK'.trans_le (by nlinarith only [hh_pos, hk_pos])
    nlinarith only [h1, ha1, hk_ge]
  have hε1 : ε < (60 : ℝ) / 1000 :=
    k1_eq29_step (by norm_num) hε_lt01.le (by norm_num) (by norm_num) (by norm_num)
      (h28_29 ((877 : ℝ) / 1000) ((986 : ℝ) / 1000) ((1877 : ℝ) / 1000)
        (by norm_num) (by rw [le_sub_iff_add_le]; have := (div_le_iff₀ ha_pos).mpr (by linarith only [ha1] : (1 : ℝ) ≤ (123 / 1000) * a); linarith only [this])
        (by norm_num) (by rw [le_sub_iff_add_le]; have := (div_le_iff₀ hk_pos).mpr (by nlinarith only [hk1, hε_lt01, hk_ge] : (k - 1) * ε ≤ (14 / 1000) * k); linarith only [this])
        (by norm_num) (by have := (le_div_iff₀ hk_pos).mpr (by linarith only [hk1] : (877 : ℝ) / 1000 * k ≤ 1); linarith only [this])
        (by norm_num))
      (by norm_num)
  have ha2 : (1477 : ℝ) / 100 < a := by
    have h1 : (94 : ℝ) / 106 < (1 - ε) / (1 + ε) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith only [hε_pos])]; linarith only [hε1]
    have h2 : (94 : ℝ) / 106 < a * ε := h1.trans h27
    nlinarith only [h2, hε1, ha_pos]
  have hk2 : k < (1073 : ℝ) / 1000 := by
    have h1 : a * (k - 1) < k := hAK'.trans_le (by nlinarith only [hh_pos, hk_pos])
    nlinarith only [h1, ha2, hk_ge]
  have hε2 : ε < (48 : ℝ) / 1000 :=
    k1_eq29_step (by norm_num) hε_lt01.le (by norm_num) (by norm_num) (by norm_num)
      (h28_29 ((932 : ℝ) / 1000) ((995 : ℝ) / 1000) ((1931 : ℝ) / 1000)
        (by norm_num) (by rw [le_sub_iff_add_le]; have := (div_le_iff₀ ha_pos).mpr (by linarith only [ha2] : (1 : ℝ) ≤ (68 / 1000) * a); linarith only [this])
        (by norm_num) (by rw [le_sub_iff_add_le]; have := (div_le_iff₀ hk_pos).mpr (by nlinarith only [hk2, hε1, hk_ge] : (k - 1) * ε ≤ (5 / 1000) * k); linarith only [this])
        (by norm_num) (by have := (le_div_iff₀ hk_pos).mpr (by linarith only [hk2] : (931 : ℝ) / 1000 * k ≤ 1); linarith only [this])
        (by norm_num))
      (by norm_num)
  have ha3 : (1892 : ℝ) / 100 < a := by
    have h1 : (952 : ℝ) / 1048 < (1 - ε) / (1 + ε) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith only [hε_pos])]; linarith only [hε2]
    have h2 : (952 : ℝ) / 1048 < a * ε := h1.trans h27
    nlinarith only [h2, hε2, ha_pos]
  have hk3 : k < (1056 : ℝ) / 1000 := by
    have h1 : a * (k - 1) < k := hAK'.trans_le (by nlinarith only [hh_pos, hk_pos])
    nlinarith only [h1, ha3, hk_ge]
  have hε3 : ε < (45 : ℝ) / 1000 :=
    k1_eq29_step (by norm_num) hε_lt01.le (by norm_num) (by norm_num) (by norm_num)
      (h28_29 ((947 : ℝ) / 1000) ((997 : ℝ) / 1000) ((1946 : ℝ) / 1000)
        (by norm_num) (by rw [le_sub_iff_add_le]; have := (div_le_iff₀ ha_pos).mpr (by linarith only [ha3] : (1 : ℝ) ≤ (53 / 1000) * a); linarith only [this])
        (by norm_num) (by rw [le_sub_iff_add_le]; have := (div_le_iff₀ hk_pos).mpr (by nlinarith only [hk3, hε2, hk_ge] : (k - 1) * ε ≤ (3 / 1000) * k); linarith only [this])
        (by norm_num) (by have := (le_div_iff₀ hk_pos).mpr (by linarith only [hk3] : (946 : ℝ) / 1000 * k ≤ 1); linarith only [this])
        (by norm_num))
      (by norm_num)
  have ha4 : (203 : ℝ) / 10 < a := by
    have h1 : (955 : ℝ) / 1045 < (1 - ε) / (1 + ε) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith only [hε_pos])]; linarith only [hε3]
    have h2 : (955 : ℝ) / 1045 < a * ε := h1.trans h27
    nlinarith only [h2, hε3, ha_pos]
  have hε_lb : (326 : ℝ) / 10000 < ε := by
    have h1 : (955 : ℝ) / 1045 < (1 - ε) / (1 + ε) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith only [hε_pos])]; linarith only [hε3]
    have h2 : (955 : ℝ) / 1045 < a * ε := h1.trans h27
    nlinarith only [h2, ha_lt28, hε_pos]
  have hR_ub : R < (22 : ℝ) / 10 := by
    have h28' := h28_raw ((95 : ℝ) / 100) ((997 : ℝ) / 1000)
      (by norm_num) (by
        have : 1 / a ≤ (5 : ℝ) / 100 := (div_le_iff₀ ha_pos).mpr (by linarith only [ha4])
        linarith only [hJ_le_1a, this])
      (by norm_num) (by
        rw [le_sub_iff_add_le]
        have := (div_le_iff₀ hk_pos).mpr (by nlinarith only [hk3, hε3, hk_ge] : (k - 1) * ε ≤ (3 / 1000) * k)
        linarith only [this])
    have hRHS : (1 + ε) * (Δ + ε) * (Δ + 2 * ε) ^ 2 < ((1045 : ℝ) / 1000) ^ 2 * ((109 : ℝ) / 100) ^ 2 := by
      have h12 : (1 + ε) * (Δ + ε) < ((1045 : ℝ) / 1000) ^ 2 := by nlinarith only [hε3, hΔ_lt1, hΔ_pos, hε_pos]
      have h4 : (Δ + 2 * ε) ^ 2 < ((109 : ℝ) / 100) ^ 2 := by nlinarith only [hε3, hΔ_lt1, hΔ_pos, hε_pos]
      exact mul_lt_mul h12 h4.le (sq_pos_of_pos (by linarith only [hΔ_pos, hε_pos])) (by positivity)
    have hLHS : 4 * ((95 : ℝ) / 100) * ((997 : ℝ) / 1000) * ((326 : ℝ) / 10000) * R ^ 3 <
        4 * R * (R + ε) ^ 2 * (ε + b1) * ((95 : ℝ) / 100) * ((997 : ℝ) / 1000) := by
      have hR2 : R ^ 2 < (R + ε) ^ 2 := by nlinarith only [hR_pos, hε_pos]
      have hR3 : R ^ 3 < R * (R + ε) ^ 2 := by nlinarith only [hR2, hR_pos]
      have hprod : ((326 : ℝ) / 10000) * R ^ 3 < (ε + b1) * (R * (R + ε) ^ 2) :=
        mul_lt_mul (by linarith only [hε_lb, hb1_nn]) hR3.le (by positivity) (by linarith only [hε_pos, hb1_nn])
      linarith only [hprod]
    by_contra hc; push Not at hc
    have hR3 : ((22 : ℝ) / 10) ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ (by norm_num) hc 3
    have hnum : ((1045 : ℝ) / 1000) ^ 2 * ((109 : ℝ) / 100) ^ 2 <
        4 * ((95 : ℝ) / 100) * ((997 : ℝ) / 1000) * ((326 : ℝ) / 10000) * ((22 : ℝ) / 10) ^ 3 := by
      norm_num
    nlinarith only [h28', hRHS, hLHS, hR3, hnum]
  have h1R_nn : 0 ≤ 1 - 1 / R := by have : 1 / R < 1 := (div_lt_one hR_pos).mpr hR_lb; linarith only [this]
  have h1R_lt : 1 - 1 / R < 1 - 1 / ((22 : ℝ) / 10) := by
    have : 1 / ((22 : ℝ) / 10) < 1 / R := div_lt_div_of_pos_left one_pos hR_pos hR_ub
    linarith only [this]
  have hδ_ub1 : δ < (31 : ℝ) / 1000 := by
    have h5 : h ≤ a * ε := by rw [hR_eq]; nlinarith only [hR_lb, hh_pos, hε_pos]
    have h6 : h * ε ≤ a * ε ^ 2 := by nlinarith only [h5, hε_pos]
    have h_ub : δ ≤ a * ε ^ 2 * (1 - 1 / R) := hδ_le.trans (mul_le_mul_of_nonneg_right h6 h1R_nn)
    have h_ae2 : a * ε ^ 2 < 28 * ((45 : ℝ) / 1000) ^ 2 := by
      have hε2 : ε ^ 2 < ((45 : ℝ) / 1000) ^ 2 := by nlinarith only [hε3, hε_pos]
      exact (mul_lt_mul_of_pos_left hε2 ha_pos).trans (mul_lt_mul_of_pos_right ha_lt28 (by norm_num))
    nlinarith only [h_ub, h_ae2, h1R_lt, h1R_nn]
  have hae : (944 : ℝ) / 1000 < a * ε := by
    have hnum : (944 : ℝ) / 1000 * ((1 + f) * R) < (1 - δ) * (R + ε) := by
      have h1 : (944 : ℝ) / 1000 * (1 + f) ≤ (944 : ℝ) / 1000 * (1 + ε) := by linarith only [hf_le_ε]
      have h2 : (944 : ℝ) / 1000 * (1 + ε) < (969 : ℝ) / 1000 * (1 + ε / ((22 : ℝ) / 10)) := by
        nlinarith only [hε3, hε_pos]
      have h3 : 1 + ε / ((22 : ℝ) / 10) < (R + ε) / R := by
        have hfrac : (R + ε) / R = 1 + ε / R := by field_simp [hR_pos.ne']
        have hlt : ε / ((22 : ℝ) / 10) < ε / R := div_lt_div_of_pos_left hε_pos hR_pos hR_ub
        linarith only [hfrac, hlt]
      have hB : (969 : ℝ) / 1000 * (1 + ε / ((22 : ℝ) / 10)) < (1 - δ) * ((R + ε) / R) :=
        mul_lt_mul (by linarith only [hδ_ub1]) h3.le (by positivity) (by linarith only [hδ_ub1])
      have h5 : (944 : ℝ) / 1000 * (1 + f) < (1 - δ) * ((R + ε) / R) := (h1.trans_lt h2).trans hB
      have hmul := mul_lt_mul_of_pos_right h5 hR_pos
      have hL : (944 : ℝ) / 1000 * (1 + f) * R = (944 : ℝ) / 1000 * ((1 + f) * R) := by ring
      have hRr : (1 - δ) * ((R + ε) / R) * R = (1 - δ) * (R + ε) := by
        rw [mul_assoc, div_mul_cancel₀ _ hR_pos.ne']
      linarith only [hmul, hL, hRr]
    have h1 : (944 : ℝ) / 1000 * ((1 + f) * R) < a * ε * ((1 + f) * R) := by
      linarith only [hnum, h1δ_ae]
    exact lt_of_mul_lt_mul_right h1 (mul_pos (by linarith only [hf_pos]) hR_pos).le
  have hh_lb : (420 : ℝ) / 1000 < h := by
    rw [hR_eq] at hae; nlinarith only [hae, hR_ub, hε3, hh_pos]
  have hk_ub : k < (1031 : ℝ) / 1000 := by
    have h1 : a * (k - 1) < k * (1 - (420 : ℝ) / 1000) := by nlinarith only [hAK', hh_lb, hk_pos]
    nlinarith only [h1, ha4, hk_ge]
  have hJ_ub : J / (1 + f) ≤ (27 : ℝ) / 1000 := by
    have h4 : J / (1 + f) ≤ J := div_le_self hJ_pos.le (by linarith only [hf_pos])
    have h5 : (1 - 1 / ((22 : ℝ) / 10)) * (1 / a) ≤ (27 : ℝ) / 1000 := by
      have : 1 / a ≤ 1 / ((203 : ℝ) / 10) := div_le_div_of_nonneg_left one_pos.le (by norm_num) ha4.le
      nlinarith only [this]
    calc J / (1 + f) ≤ J := h4
      _ ≤ (1 - 1 / R) * (1 / a) := hJ_R
      _ ≤ (1 - 1 / ((22 : ℝ) / 10)) * (1 / a) := mul_le_mul_of_nonneg_right h1R_lt.le (div_pos one_pos ha_pos).le
      _ ≤ (27 : ℝ) / 1000 := h5
  have hε_ub : ε < (42 : ℝ) / 1000 :=
    k1_eq29_step (ε0 := (42 : ℝ) / 1000) (cA := (973 : ℝ) / 1000) (cL := (998 : ℝ) / 1000) (cR := (1969 : ℝ) / 1000)
      (by norm_num) hε_lt01.le (by norm_num) (by norm_num) (by norm_num)
      (k1_eq29_of_eq28 hε_pos hε_lt01 hk_ge hR_lb hΔ_pos hΔ_lt1 hb1_nn hb1_le_Δ hR_ge_db
        (by norm_num) (by norm_num) (by norm_num)
        (by have := (le_div_iff₀ hk_pos).mpr (by linarith only [hk_ub] : (969 : ℝ) / 1000 * k ≤ 1); linarith only [this])
        (by norm_num)
        (h28_raw ((973 : ℝ) / 1000) ((998 : ℝ) / 1000) (by norm_num) (by linarith only [hJ_ub])
          (by norm_num) (by
            rw [le_sub_iff_add_le]
            have := (div_le_iff₀ hk_pos).mpr (by nlinarith only [hk_ub, hε3, hk_ge] : (k - 1) * ε ≤ (2 / 1000) * k)
            linarith only [this])))
      (by norm_num)
  have ha_lb : (224 : ℝ) / 10 < a := by nlinarith only [hae, hε_ub, ha_pos]
  exact ⟨hε_lb, hε_ub, ha_lb, hR_ub, hk_ub⟩

/-- `1 - δ ≤ h * M * p0 * R` from `(DQ)` and the lambda ratio. -/
lemma k1_oneSubDelta_le {h k u n R M T Δ δ f p0 j0 Hk Hsc w x_ N0 D0 : ℝ}
    (hh : 0 < h) (hk0 : 0 < k) (hk_ge : 1 ≤ k) (hu_pos : 0 < u) (hn : n = 1 - k)
    (hR_pos : 0 < R) (hR_lb : 1 < R) (hΔ : Δ = k * R - u) (hΔ_lt1 : Δ < 1) (hT : T = R - Δ)
    (hj0 : j0 = min (1 : ℝ) (k / u)) (hHk : Hk = k * (1 - δ) + h * f) (hf_pos : 0 < f)
    (hH_pos : 0 < Hsc) (hHk_pos : 0 < Hk) (hM_pos : 0 < M)
    (hD0_pos : 0 < D0) (hw_pos : 0 < w) (hx_lb : w / R ≤ x_)
    (hj_le_j0 : N0 / D0 ≤ j0) (hN0_le : N0 ≤ p0 * w)
    (hDQ : Hk * (u * x_ + n * w) ≤ h * M * (u * N0 + n * D0))
    (hHk_ratio : Hk / (k * Hsc) ≤ Hk * T * j0 / (Hsc * (u * j0 + n))) :
    1 - δ ≤ h * M * p0 * R := by
  have hj0_p : 0 < j0 := by rw [hj0]; exact lt_min one_pos (div_pos hk0 hu_pos)
  have huj0n_p : 0 < u * j0 + n := by
    rcases le_or_gt u k with huk | hku
    · have hj : j0 = 1 := by rw [hj0]; exact min_eq_left ((one_le_div hu_pos).mpr huk)
      rw [hj]; rw [hn]
      have h1' : k * R - u < 1 := by rw [← hΔ]; exact hΔ_lt1
      have hkR := mul_lt_mul_of_pos_left hR_lb hk0
      linarith only [h1', hkR]
    · have hj : j0 = k / u := by rw [hj0]; exact min_eq_right ((div_le_one hu_pos).mpr hku.le)
      rw [hj]; rw [hn]; field_simp [hu_pos.ne']; norm_num
  have hDQ_p0 : Hk * T * j0 ≤ h * M * (u * j0 + n) * p0 * R := by
    have h1 : u * N0 + n * D0 ≤ (u * j0 + n) * p0 * w / j0 := by
      have hN0_le_j0D0 : N0 ≤ j0 * D0 := (div_le_iff₀ hD0_pos).mp hj_le_j0
      have hn_np : n ≤ 0 := by rw [hn]; linarith only [hk_ge]
      have h_j0 : j0 * (u * N0 + n * D0) ≤ (u * j0 + n) * N0 := by
        nlinarith only [hN0_le_j0D0, hn_np]
      have h_w : (u * j0 + n) * N0 ≤ (u * j0 + n) * (p0 * w) :=
        mul_le_mul_of_nonneg_left hN0_le huj0n_p.le
      rw [le_div_iff₀ hj0_p]; linarith only [h_j0, h_w]
    have h2 : Hk * (u * (w / R) + n * w) ≤ Hk * (u * x_ + n * w) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hx_lb, hu_pos]) hHk_pos.le
    have h3 : u * (w / R) + n * w = T * w / R := by rw [hT, hΔ, hn]; field_simp [hR_pos.ne']; ring
    have h4 : h * M * (u * N0 + n * D0) ≤ h * M * ((u * j0 + n) * p0 * w / j0) :=
      mul_le_mul_of_nonneg_left h1 (mul_pos hh hM_pos).le
    have h5 : Hk * (T * w / R) ≤ h * M * ((u * j0 + n) * p0 * w / j0) := by
      rw [h3] at h2; linarith only [h2, hDQ, h4]
    have h6 : w * (Hk * T * j0) ≤ w * (h * M * (u * j0 + n) * p0 * R) := by
      have hmul := mul_le_mul_of_nonneg_right h5 (mul_pos hR_pos hj0_p).le
      have hL : Hk * (T * w / R) * (R * j0) = w * (Hk * T * j0) := by
        calc Hk * (T * w / R) * (R * j0)
            = Hk * j0 * ((T * w / R) * R) := by ring
          _ = Hk * j0 * (T * w) := by rw [div_mul_cancel₀ _ hR_pos.ne']
          _ = w * (Hk * T * j0) := by ring
      have hRr : h * M * ((u * j0 + n) * p0 * w / j0) * (R * j0) = w * (h * M * (u * j0 + n) * p0 * R) := by
        calc h * M * ((u * j0 + n) * p0 * w / j0) * (R * j0)
            = h * M * R * (((u * j0 + n) * p0 * w / j0) * j0) := by ring
          _ = h * M * R * ((u * j0 + n) * p0 * w) := by rw [div_mul_cancel₀ _ hj0_p.ne']
          _ = w * (h * M * (u * j0 + n) * p0 * R) := by ring
      linarith only [hmul, hL, hRr]
    exact le_of_mul_le_mul_left h6 hw_pos
  have hlam17_1 : Hk * (u * j0 + n) ≤ Hk * (k * T * j0) := by
    have hle := (div_le_div_iff₀ (mul_pos hk0 hH_pos) (mul_pos hH_pos huj0n_p)).mp hHk_ratio
    exact le_of_mul_le_mul_left (by linarith only [hle]) hH_pos
  have h1δ_le : 1 - δ ≤ h * M * p0 * R := by
    have h1 : Hk * (u * j0 + n) ≤ k * (h * M * (u * j0 + n) * p0 * R) := by
      have hmul := mul_le_mul_of_nonneg_left hDQ_p0 hk0.le
      linarith only [hlam17_1, hmul]
    have h2 : Hk ≤ k * (h * M * p0 * R) :=
      le_of_mul_le_mul_right (by linarith only [h1]) huj0n_p
    have h3 : k * (1 - δ) ≤ Hk := by rw [hHk]; linarith only [mul_pos hh hf_pos]
    exact le_of_mul_le_mul_left (by linarith only [h3, h2]) hk0
  exact h1δ_le

/-- `(27)`: `(1 - ε) / (1 + ε) < a * ε`. -/
lemma k1_bound27 {a h ε R δ M p0 E f t : ℝ}
    (ha : 0 < a) (hε_pos : 0 < ε) (hR_pos : 0 < R) (hf_eq : f = ε * E)
    (hJ_pos : 0 < t - E) (ht : t < 1) (hM_le : M ≤ 1 + ε) (hM_pos : 0 < M)
    (hp0 : p0 = (1 + f - (t - E)) / (1 + ε)) (hR_eq : a * ε = h * (R + ε))
    (h1δ_le : 1 - δ ≤ h * M * p0 * R) (hδ1 : 0 < 1 - δ) (hδ_lt_ε : δ < ε) :
    (1 - ε) / (1 + ε) < a * ε := by
  have hf_lt_ε : f < ε := by
    have hE_lt1 : E < 1 := by linarith only [hJ_pos, ht]
    rw [hf_eq]; nlinarith only [hE_lt1, hε_pos]
  have hp0_lt1 : p0 < 1 := by
    rw [hp0]
    rw [div_lt_one (by linarith only [hε_pos])]
    linarith only [hf_lt_ε, hJ_pos]
  have h_ae_lb : (1 - δ) * (R + ε) ≤ a * ε * M * p0 * R := by
    rw [hR_eq]
    have := mul_le_mul_of_nonneg_right h1δ_le (by linarith only [hR_pos, hε_pos] : 0 ≤ R + ε)
    linarith only [this]
  have hMp0 : M * p0 < 1 + ε := by
    calc M * p0 < M * 1 := mul_lt_mul_of_pos_left hp0_lt1 hM_pos
      _ = M := mul_one M
      _ ≤ 1 + ε := hM_le
  have hnum : (1 - ε) * R < (1 - δ) * (R + ε) := by
    have h1 : (1 - ε) * R < (1 - δ) * R := mul_lt_mul_of_pos_right (by linarith only [hδ_lt_ε]) hR_pos
    have h2 : 0 < (1 - δ) * ε := mul_pos hδ1 hε_pos
    linarith only [h1, h2]
  rw [div_lt_iff₀ (by linarith only [hε_pos])]
  have hfin : (1 - ε) * R < a * ε * (1 + ε) * R := by
    have h1 : a * ε * M * p0 * R < a * ε * (1 + ε) * R := by
      have haε_p : 0 < a * ε := mul_pos ha hε_pos
      calc a * ε * M * p0 * R = (a * ε * R) * (M * p0) := by ring
        _ < (a * ε * R) * (1 + ε) := mul_lt_mul_of_pos_left hMp0 (mul_pos haε_p hR_pos)
        _ = a * ε * (1 + ε) * R := by ring
    linarith only [hnum, h_ae_lb, h1]
  exact lt_of_mul_lt_mul_right hfin hR_pos.le

/-- `1 + ε / R ≤ S * p0`. -/
lemma k1_Sp_gt1 {a h ε R k t E f τ w x_ b1 Δ S p0 : ℝ}
    (ha : 0 < a) (hh : 0 < h) (hk0 : 0 < k) (hk_ge : 1 ≤ k) (ha_lt28 : a < 28)
    (hε_pos : 0 < ε) (hε_lt01 : ε < (1 : ℝ) / 10) (hR_pos : 0 < R) (hR_lb : 1 < R)
    (hS : S = (R + ε) / (1 + f - τ)) (hp0 : p0 = (1 + f - (t - E)) / (1 + ε))
    (hτ_lt : τ < 1 + f) (hτ_pos : 0 < τ) (hf_pos : 0 < f) (hE_pos : 0 < E)
    (hJ_pos : 0 < t - E) (ht : t < 1) (hax_lb : x_ + (t - E) ≤ w) (hx_lb : w / R ≤ x_)
    (hw_pos : 0 < w) (hw_ub : w ≤ 1 / a) (h27 : (1 - ε) / (1 + ε) < a * ε)
    (hAK' : a * (k - 1) < k * (1 - h))
    (h18 : 4 * R * (R + ε) * (ε + b1) ≤ (Δ + ε) * (Δ + 2 * ε) ^ 2) (hb_nn0 : 0 ≤ b1)
    (hΔ_pos : 0 < Δ) (h19 : ε < (k - Δ / R) * (R - 1)) :
    1 + ε / R ≤ S * p0 := by
  have hlam1_p : 0 < 1 + ε := by linarith only [hε_pos]
  have h1fτ_p : 0 < 1 + f - τ := by linarith only [hτ_lt]
  have hSp0 : S * p0 = (R + ε) * ((1 + f - (t - E)) / ((1 + ε) * (1 + f - τ))) := by
    rw [hS, hp0]
    field_simp [(by linarith only [hε_pos] : 1 + ε ≠ 0), h1fτ_p.ne']
  rw [hSp0]
  have h1' : (R + ε) * (1 - (t - E) / (1 + f)) / (1 + ε) ≤ (R + ε) * ((1 + f - (t - E)) / ((1 + ε) * (1 + f - τ))) := by
    have h1f_p : 0 < 1 + f := by linarith only [hf_pos]
    have hfrac : (1 + f - (t - E)) / (1 + f) ≤ (1 + f - (t - E)) / (1 + f - τ) := by
      apply div_le_div_of_nonneg_left _ h1fτ_p (by linarith only [hτ_pos])
      have hE_lt1 : E < 1 := by linarith only [hJ_pos, ht]
      linarith only [ht, hf_pos, hE_pos]
    calc (R + ε) * (1 - (t - E) / (1 + f)) / (1 + ε)
        = (R + ε) * ((1 + f - (t - E)) / (1 + f)) / (1 + ε) := by
            have : 1 - (t - E) / (1 + f) = (1 + f - (t - E)) / (1 + f) := by field_simp [h1f_p.ne']
            rw [this]
      _ ≤ (R + ε) * ((1 + f - (t - E)) / (1 + f - τ)) / (1 + ε) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac (by linarith only [hR_pos, hε_pos])) hlam1_p.le
      _ = (R + ε) * ((1 + f - (t - E)) / ((1 + ε) * (1 + f - τ))) := by
          rw [mul_div_assoc, div_div, mul_comm (1 + f - τ) (1 + ε)]
  have h2' : 1 + ε / R ≤ (R + ε) * (1 - (t - E) / (1 + f)) / (1 + ε) := by
    have hJ_R : (t - E) / (1 + f) ≤ (1 - 1 / R) / a := by
      have hJ' : t - E ≤ (1 - 1 / R) * w := by
        have : w - w / R = (1 - 1 / R) * w := by ring
        linarith only [hax_lb, hx_lb, this]
      have h1R_nn : 0 ≤ 1 - 1 / R := by have : 1 / R < 1 := (div_lt_one hR_pos).mpr hR_lb; linarith only [this]
      have hdiv := div_le_div₀ (mul_nonneg h1R_nn hw_pos.le) hJ' one_pos (by linarith only [hf_pos] : (1 : ℝ) ≤ 1 + f)
      rw [div_one] at hdiv
      calc (t - E) / (1 + f) ≤ (1 - 1 / R) * w := hdiv
        _ ≤ (1 - 1 / R) * (1 / a) := mul_le_mul_of_nonneg_left hw_ub h1R_nn
        _ = (1 - 1 / R) / a := by ring
    rw [le_div_iff₀ hlam1_p]
    have ha1' : (818 : ℝ) / 100 < a := by
      have h1'' : (9 : ℝ) / 11 < (1 - ε) / (1 + ε) := by
        rw [div_lt_div_iff₀ (by norm_num) hlam1_p]; linarith only [hε_lt01]
      nlinarith only [h1''.trans h27, hε_lt01, ha]
    have hk1' : k < (114 : ℝ) / 100 := by
      have h1'' : a * (k - 1) < k := hAK'.trans_le (by nlinarith only [hh, hk0])
      nlinarith only [h1'', ha1', hk_ge]
    have hε_gt029 : (292 : ℝ) / 10000 < ε := by
      have h1'' : (9 : ℝ) / 11 < (1 - ε) / (1 + ε) := by
        rw [div_lt_div_iff₀ (by norm_num) hlam1_p]; linarith only [hε_lt01]
      nlinarith only [h1''.trans h27, ha_lt28, hε_pos]
    have hΔ_gt038 : (38 : ℝ) / 100 < Δ := by
      by_contra hc; push Not at hc
      have h18' : 4 * ε < (Δ + ε) * (Δ + 2 * ε) ^ 2 := by
        have hb_nn : 0 ≤ b1 := hb_nn0
        have h1'' : 1 < R * (R + ε) := by nlinarith only [hR_lb, hε_pos]
        nlinarith only [h18, h1'', hb_nn, hε_pos]
      rcases le_or_gt ε ((5 : ℝ) / 100) with hε_lo | hε_hi
      · have h1'' : Δ + ε ≤ (43 : ℝ) / 100 := by linarith only [hc, hε_lo]
        have h2'' : Δ + 2 * ε ≤ (48 : ℝ) / 100 := by linarith only [hc, hε_lo]
        nlinarith only [h18', h1'', h2'', hε_gt029, hΔ_pos, hε_pos]
      · have h1'' : Δ + ε ≤ (48 : ℝ) / 100 := by linarith only [hc, hε_lt01]
        have h2'' : Δ + 2 * ε ≤ (58 : ℝ) / 100 := by linarith only [hc, hε_lt01]
        nlinarith only [h18', h1'', h2'', hε_hi, hΔ_pos, hε_pos]
    have hR1_lb : ((122 : ℝ) / 100) * ε < R - 1 := by
      by_contra hc; push Not at hc
      have hR_hi : R < (1122 : ℝ) / 1000 := by linarith only [hc, hε_lt01]
      have hd_lb : (3386 : ℝ) / 10000 < Δ / R := by
        rw [lt_div_iff₀ hR_pos]; nlinarith only [hΔ_gt038, hR_hi]
      have hkd_ub : k - Δ / R < (8014 : ℝ) / 10000 := by linarith only [hk1', hd_lb]
      have h1'' : (k - Δ / R) * (R - 1) ≤ ((8014 : ℝ) / 10000) * (((122 : ℝ) / 100) * ε) :=
        mul_le_mul hkd_ub.le hc (by linarith only [hR_lb]) (by norm_num)
      nlinarith only [h19, h1'', hε_pos]
    have hdiff : (R + ε) * (1 - (1 - 1 / R) / a) - (1 + ε / R) * (1 + ε) =
        (R - 1) * (1 - (R + ε) / (a * R)) - ε * (1 + ε) / R := by
      field_simp [hR_pos.ne', ha.ne']; ring
    have hfac_lb : (865 : ℝ) / 1000 < 1 - (R + ε) / (a * R) := by
      have : (R + ε) / (a * R) < (135 : ℝ) / 1000 := by
        rw [div_lt_iff₀ (mul_pos ha hR_pos)]
        nlinarith only [ha1', hR_lb, hε_lt01, hε_pos]
      linarith only [this]
    have hpos_d : 0 ≤ (R - 1) * (1 - (R + ε) / (a * R)) - ε * (1 + ε) / R := by
      have h1'' : (((122 : ℝ) / 100) * ε) * ((865 : ℝ) / 1000) < (R - 1) * (1 - (R + ε) / (a * R)) :=
        mul_lt_mul hR1_lb hfac_lb.le (by norm_num) (by linarith only [hR_lb])
      have h2'' : ε * (1 + ε) / R < ε * (1 + ε) / ((1 : ℝ) + ((122 : ℝ) / 100) * ε) :=
        div_lt_div_of_pos_left (mul_pos hε_pos hlam1_p) (by linarith only [hε_pos]) (by linarith only [hR1_lb])
      have h3'' : ε * (1 + ε) / ((1 : ℝ) + ((122 : ℝ) / 100) * ε) ≤ (((122 : ℝ) / 100) * ε) * ((865 : ℝ) / 1000) := by
        rw [div_le_iff₀ (by linarith only [hε_pos])]
        nlinarith only [hε_pos, hε_lt01]
      linarith only [h1'', h2'', h3'']
    have hmono : (R + ε) * (1 - (1 - 1 / R) / a) ≤ (R + ε) * (1 - (t - E) / (1 + f)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hJ_R]) (by linarith only [hR_pos, hε_pos])
    linarith only [hdiff, hpos_d, hmono]
  exact h2'.trans h1'

/-- The scaled `(7)`: from the perpendicularity row and `(8)`. -/
lemma k1_scale7 {a ε R τ S D0 N0 Hsc σ x_ w : ℝ}
    (ha : 0 < a) (hε_pos : 0 < ε) (hR_pos : 0 < R) (hH_pos : 0 < Hsc) (hw_pos : 0 < w)
    (hD0_pos : 0 < D0) (hσ : σ = R * x_ - w) (hx_pos : 0 < x_) (hτ_pos : 0 < τ) (hS_pos : 0 < S)
    (hm_pos : 0 < R * (N0 / D0) - 1) (hax_ub : w ≤ R * x_) (hx_lb : w / R ≤ x_)
    (hperp_sc : a * ε * (R * N0 - D0) ≤ Hsc * (σ + τ))
    (h8 : S * τ * (D0 / w) + w * (R * (x_ / w) - 1) * (1 + ε * (x_ / w)) ≤
      ε * (R * (N0 / D0) - 1) * (D0 / w)) :
    S * (D0 / w) * (a * ε * (D0 / w) / Hsc) -
      ((R * (x_ / w) - 1) / (R * (N0 / D0) - 1)) * (S * (D0 / w) - 1 - ε / R) ≤ ε * (D0 / w) / w := by
  have hτ_lb : (a * ε * (D0 / w) / Hsc) * (R * (N0 / D0) - 1) - (R * (x_ / w) - 1) ≤ τ / w := by
    have hdiv := div_le_div_of_nonneg_right hperp_sc (mul_pos hH_pos hw_pos).le
    have hL : a * ε * (R * N0 - D0) / (Hsc * w) =
        (a * ε * (D0 / w) / Hsc) * (R * (N0 / D0) - 1) := by
      field_simp [hH_pos.ne', hw_pos.ne', hD0_pos.ne']
    have hRr : Hsc * (σ + τ) / (Hsc * w) = (R * (x_ / w) - 1) + τ / w := by
      rw [hσ]; field_simp [hH_pos.ne', hw_pos.ne']
    linarith only [hdiv, hL, hRr]
  have h8_div : S * (D0 / w) * (τ / w) + (R * (x_ / w) - 1) * (1 + ε * (x_ / w)) ≤
      ε * (R * (N0 / D0) - 1) * (D0 / w) / w := by
    have hdiv := div_le_div_of_nonneg_right h8 hw_pos.le
    have hL : (S * τ * (D0 / w) + w * (R * (x_ / w) - 1) * (1 + ε * (x_ / w))) / w =
        S * (D0 / w) * (τ / w) + (R * (x_ / w) - 1) * (1 + ε * (x_ / w)) := by
      field_simp [hw_pos.ne']
    linarith only [hdiv, hL]
  have hSp_nn : 0 ≤ S * (D0 / w) := mul_nonneg hS_pos.le (div_nonneg hD0_pos.le hw_pos.le)
  have hsub := mul_le_mul_of_nonneg_left hτ_lb hSp_nn
  have hcomb : (R * (N0 / D0) - 1) * (S * (D0 / w) * (a * ε * (D0 / w) / Hsc)) -
      (R * (x_ / w) - 1) * (S * (D0 / w) - 1 - ε * (x_ / w)) ≤
      (R * (N0 / D0) - 1) * (ε * (D0 / w) / w) := by
    have : ε * (R * (N0 / D0) - 1) * (D0 / w) / w = (R * (N0 / D0) - 1) * (ε * (D0 / w) / w) := by ring
    linarith only [hsub, h8_div, this]
  have hdiv_m := div_le_div_of_nonneg_right hcomb hm_pos.le
  have hη_nn : 0 ≤ R * (x_ / w) - 1 := by
    have : 1 ≤ R * (x_ / w) := by rw [mul_div_assoc', one_le_div hw_pos]; exact hax_ub
    linarith only [this]
  have hζ_ge : ε / R ≤ ε * (x_ / w) := by
    have : 1 / R ≤ x_ / w := by
      rw [div_le_div_iff₀ hR_pos hw_pos, one_mul]
      linarith only [(div_le_iff₀ hR_pos).mp hx_lb]
    have := mul_le_mul_of_nonneg_left this hε_pos.le
    rwa [mul_one_div] at this
  have hmono : S * (D0 / w) - 1 - ε * (x_ / w) ≤ S * (D0 / w) - 1 - ε / R := by linarith only [hζ_ge]
  have hL : ((R * (N0 / D0) - 1) * (S * (D0 / w) * (a * ε * (D0 / w) / Hsc)) -
      (R * (x_ / w) - 1) * (S * (D0 / w) - 1 - ε * (x_ / w))) / (R * (N0 / D0) - 1) =
      S * (D0 / w) * (a * ε * (D0 / w) / Hsc) -
        ((R * (x_ / w) - 1) / (R * (N0 / D0) - 1)) * (S * (D0 / w) - 1 - ε * (x_ / w)) := by
    rw [sub_div, mul_div_cancel_left₀ _ hm_pos.ne']; ring
  have hRr : (R * (N0 / D0) - 1) * (ε * (D0 / w) / w) / (R * (N0 / D0) - 1) = ε * (D0 / w) / w := by
    exact mul_div_cancel_left₀ _ hm_pos.ne'
  have hfrac_nn : 0 ≤ (R * (x_ / w) - 1) / (R * (N0 / D0) - 1) := div_nonneg hη_nn hm_pos.le
  linarith only [hdiv_m, hL, hRr, mul_le_mul_of_nonneg_left hmono hfrac_nn]

/-- Final assembly of `(14_raw)`. -/
lemma k1_h14_tail {ε R t E f τ S p0 b1 Δ Hk T j0 Hsc u n : ℝ}
    (hε_pos : 0 < ε) (hR_pos : 0 < R) (hS : S = (R + ε) / (1 + f - τ))
    (hp0 : p0 = (1 + f - (t - E)) / (1 + ε)) (hτ_lt : τ < 1 + f) (hτ_pos : 0 < τ)
    (hf_pos : 0 < f) (hE_pos : 0 < E) (hJ_pos : 0 < t - E) (ht : t < 1)
    (hj0_p : 0 < j0) (hb_nn0 : 0 ≤ b1) (hHk_pos : 0 < Hk) (hT_pos : 0 < T)
    (hden_p : 0 < Hsc * (u * j0 + n))
    (h14 : 4 * R * (R + ε) * S * p0 * (j0 * (ε + b1)) * Hk * T ≤
      (Δ + ε) * (Δ + 2 * ε) ^ 2 * Hsc * (u * j0 + n)) :
    4 * R * (R + ε) ^ 2 * (ε + b1) * (1 - (t - E) / (1 + f)) *
      (Hk * T * j0 / (Hsc * (u * j0 + n))) ≤ (1 + ε) * (Δ + ε) * (Δ + 2 * ε) ^ 2 := by
  have hlam1_p : 0 < 1 + ε := by linarith only [hε_pos]
  have h1fτ_p : 0 < 1 + f - τ := by linarith only [hτ_lt]
  have hSp0 : S * p0 = (R + ε) * ((1 + f - (t - E)) / ((1 + ε) * (1 + f - τ))) := by
    rw [hS, hp0]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hSp0_lb : (R + ε) * (1 - (t - E) / (1 + f)) / (1 + ε) ≤ S * p0 := by
    rw [hSp0]
    have h1f_p : 0 < 1 + f := by linarith only [hf_pos]
    have hfrac : (1 + f - (t - E)) / (1 + f) ≤ (1 + f - (t - E)) / (1 + f - τ) := by
      apply div_le_div_of_nonneg_left _ (by linarith only [hτ_lt]) (by linarith only [hτ_pos])
      have hE_lt1 : E < 1 := by linarith only [hJ_pos, ht]
      linarith only [ht, hf_pos, hE_pos]
    calc (R + ε) * (1 - (t - E) / (1 + f)) / (1 + ε)
        = (R + ε) * ((1 + f - (t - E)) / (1 + f)) / (1 + ε) := by
            have : 1 - (t - E) / (1 + f) = (1 + f - (t - E)) / (1 + f) := by field_simp [h1f_p.ne']
            rw [this]
      _ ≤ (R + ε) * ((1 + f - (t - E)) / (1 + f - τ)) / (1 + ε) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac (by linarith only [hR_pos, hε_pos])) hlam1_p.le
      _ = (R + ε) * ((1 + f - (t - E)) / ((1 + ε) * (1 + f - τ))) := by
          rw [mul_div_assoc, div_div, mul_comm (1 + f - τ) (1 + ε)]
  rw [mul_div_assoc', div_le_iff₀ hden_p]
  have hL : 4 * R * (R + ε) ^ 2 * (ε + b1) * (1 - (t - E) / (1 + f)) * (Hk * T * j0) ≤
      (1 + ε) * (4 * R * (R + ε) * (S * p0) * (j0 * (ε + b1)) * Hk * T) := by
    have hSp_mul : (R + ε) * (1 - (t - E) / (1 + f)) ≤ (1 + ε) * (S * p0) := by
      have h := mul_le_mul_of_nonneg_left hSp0_lb hlam1_p.le
      rwa [mul_div_cancel₀ _ hlam1_p.ne'] at h
    have hc_nn : 0 ≤ 4 * R * (R + ε) * (j0 * (ε + b1)) * Hk * T :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hR_pos]) (by linarith only [hR_pos, hε_pos]))
        (mul_nonneg hj0_p.le (by linarith only [hε_pos, hb_nn0]))) hHk_pos.le) hT_pos.le
    have hmul := mul_le_mul_of_nonneg_right hSp_mul hc_nn
    calc 4 * R * (R + ε) ^ 2 * (ε + b1) * (1 - (t - E) / (1 + f)) * (Hk * T * j0)
        = (R + ε) * (1 - (t - E) / (1 + f)) * (4 * R * (R + ε) * (j0 * (ε + b1)) * Hk * T) := by ring
      _ ≤ (1 + ε) * (S * p0) * (4 * R * (R + ε) * (j0 * (ε + b1)) * Hk * T) := hmul
      _ = (1 + ε) * (4 * R * (R + ε) * (S * p0) * (j0 * (ε + b1)) * Hk * T) := by ring
  exact hL.trans (by
    have := mul_le_mul_of_nonneg_left h14 hlam1_p.le
    linarith only [this])

/-- `δ < ε` from `(8)`. -/
lemma k1_delta_lt {h ε R τ f δ S D0 N0 x_ w : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hε_pos : 0 < ε) (hR_pos : 0 < R) (hR_lb : 1 < R)
    (hw_pos : 0 < w) (hD0_pos : 0 < D0) (hax_ub : w ≤ R * x_) (hN0_le_D0 : N0 ≤ D0)
    (hS : S = (R + ε) / (1 + f - τ)) (hτ_lt : τ < 1 + f) (hf_pos : 0 < f)
    (hδ_eq : δ = h * τ) (hhf_le : h * f ≤ ε / R)
    (h1 : ε * (R * (N0 / D0) - 1) * (D0 / w) ≥ S * τ * (D0 / w) + w * (R * (x_ / w) - 1) * (1 + ε * (x_ / w))) :
    τ ≤ ε * (R - 1) * (1 + f) / (R * (1 + ε)) ∧ δ < ε := by
  have hτ_ub : τ ≤ ε * (R - 1) * (1 + f) / (R * (1 + ε)) := by
    have hη_nn : 0 ≤ R * (x_ / w) - 1 := by
      have : 1 ≤ R * (x_ / w) := by
        have h1' : w ≤ R * x_ := hax_ub
        rw [mul_div_assoc', one_le_div hw_pos]; exact h1'
      linarith only [this]
    have h2 : S * τ * (D0 / w) ≤ ε * (R * (N0 / D0) - 1) * (D0 / w) := by
      have : 0 ≤ w * (R * (x_ / w) - 1) * (1 + ε * (x_ / w)) :=
        mul_nonneg (mul_nonneg hw_pos.le hη_nn) (add_nonneg zero_le_one (mul_nonneg hε_pos.le (div_nonneg (pos_of_mul_pos_right (lt_of_lt_of_le hw_pos hax_ub) hR_pos.le).le hw_pos.le)))
      linarith only [h1, this]
    have h3 : S * τ ≤ ε * (R * (N0 / D0) - 1) :=
      le_of_mul_le_mul_right h2 (div_pos hD0_pos hw_pos)
    have h4 : S * τ ≤ ε * (R - 1) := h3.trans (by
      have hND : N0 / D0 ≤ 1 := (div_le_one hD0_pos).mpr hN0_le_D0
      have hRN : R * (N0 / D0) - 1 ≤ R - 1 := by nlinarith only [hND, hR_pos]
      exact mul_le_mul_of_nonneg_left hRN hε_pos.le)
    rw [hS] at h4
    have hden_p : 0 < 1 + f - τ := by linarith only [hτ_lt]
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_p] at h4
    rw [le_div_iff₀ (mul_pos hR_pos (by linarith only [hε_pos]))]
    linarith only [h4]
  have hδ_lt_ε : δ < ε := by
    have hlam_p : 0 < R * (1 + ε) := mul_pos hR_pos (by linarith only [hε_pos])
    have h1 : δ * (R * (1 + ε)) ≤ ε * (R - 1) * (h + h * f) := by
      rw [hδ_eq]
      have hmul := mul_le_mul_of_nonneg_left hτ_ub hh.le
      have hmul2 := mul_le_mul_of_nonneg_right hmul hlam_p.le
      have hRr : h * (ε * (R - 1) * (1 + f) / (R * (1 + ε))) * (R * (1 + ε)) = ε * (R - 1) * (h + h * f) := by
        rw [mul_assoc, mul_comm (ε * (R - 1) * (1 + f) / (R * (1 + ε))) (R * (1 + ε)), mul_div_cancel₀ _ hlam_p.ne']; ring
      linarith only [hmul2, hRr]
    have h2 : h + h * f < (1 + ε) := by
      have : ε / R < ε := (div_lt_iff₀ hR_pos).mpr (by nlinarith only [hR_lb, hε_pos])
      linarith only [hh1, hhf_le, this]
    have h3 : ε * (R - 1) * (h + h * f) < ε * (R * (1 + ε)) := by
      have hL : ε * (R - 1) * (h + h * f) < ε * (R - 1) * (1 + ε) :=
        mul_lt_mul_of_pos_left h2 (mul_pos hε_pos (by linarith only [hR_lb]))
      have hRr : ε * (R - 1) * (1 + ε) < ε * (R * (1 + ε)) := by
        have hlam1_p : 0 < 1 + ε := by linarith only [hε_pos]
        nlinarith only [hε_pos, hlam1_p]
      linarith only [hL, hRr]
    exact lt_of_mul_lt_mul_right (by linarith only [h1, h3]) hlam_p.le
  exact ⟨hτ_ub, hδ_lt_ε⟩

/-- `(1 - δ) * (R + ε) ≤ a * ε * (1 + f) * R` and `δ ≤ h * ε * (1 - 1 / R)`. -/
lemma k1_delta_bounds {a h ε R δ M p0 E f t τ : ℝ}
    (hh : 0 < h) (hε_pos : 0 < ε) (hR_pos : 0 < R) (hR_lb : 1 < R) (hf_eq : f = ε * E)
    (hJ_pos : 0 < t - E) (ht : t < 1) (hf_pos : 0 < f) (hp0_pos : 0 < p0)
    (hM_le : M ≤ 1 + ε) (hp0 : p0 = (1 + f - (t - E)) / (1 + ε))
    (h1δ_le : 1 - δ ≤ h * M * p0 * R) (hR_eq : a * ε = h * (R + ε))
    (hδ_eq : δ = h * τ) (hτ_ub : τ ≤ ε * (R - 1) * (1 + f) / (R * (1 + ε))) :
    f ≤ ε ∧ δ ≤ h * ε * (1 - 1 / R) ∧ (1 - δ) * (R + ε) ≤ a * ε * (1 + f) * R := by
  have hf_le_ε_b : f ≤ ε := by
    have hE_lt1 : E < 1 := by linarith only [hJ_pos, ht]
    rw [hf_eq]; nlinarith only [hE_lt1, hε_pos]
  have hδ_le_b : δ ≤ h * ε * (1 - 1 / R) := by
    have hlam1_p : 0 < (1 + ε) := by linarith only [hε_pos]
    have hnum : 0 ≤ ε * (R - 1) := mul_nonneg hε_pos.le (sub_nonneg.mpr hR_lb.le)
    have hfrac : ε * (R - 1) * (1 + f) / (R * (1 + ε)) ≤ ε * (R - 1) / R := by
      apply (div_le_div_iff₀ (mul_pos hR_pos hlam1_p) hR_pos).mpr
      have hle : 1 + f ≤ (1 + ε) := by linarith only [hf_le_ε_b]
      linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hnum) hR_pos.le]
    have hbound := mul_le_mul_of_nonneg_left (hτ_ub.trans hfrac) hh.le
    rw [hδ_eq]
    convert hbound using 1
    field_simp [hR_pos.ne']
  have h1δ_ae_b : (1 - δ) * (R + ε) ≤ a * ε * (1 + f) * R := by
    have hp0_le : p0 ≤ (1 + f) / (1 + ε) := by
      rw [hp0]; exact div_le_div_of_nonneg_right (by linarith only [hJ_pos]) (by linarith only [hε_pos])
    have hMp0 : M * p0 ≤ 1 + f := by
      calc M * p0 ≤ (1 + ε) * ((1 + f) / (1 + ε)) := mul_le_mul hM_le hp0_le hp0_pos.le (by linarith only [hε_pos])
        _ = 1 + f := mul_div_cancel₀ _ (by linarith only [hε_pos])
    have h1 := mul_le_mul_of_nonneg_right h1δ_le (by linarith only [hR_pos, hε_pos] : 0 ≤ R + ε)
    have h2 : h * (R + ε) * R * (M * p0) ≤ h * (R + ε) * R * (1 + f) :=
      mul_le_mul_of_nonneg_left hMp0 (mul_nonneg (mul_nonneg hh.le (by linarith only [hR_pos, hε_pos])) hR_pos.le)
    have h3 : (1 - δ) * (R + ε) ≤ h * (R + ε) * (1 + f) * R :=
      calc (1 - δ) * (R + ε) ≤ h * M * p0 * R * (R + ε) := h1
        _ = h * (R + ε) * R * (M * p0) := by ring
        _ ≤ h * (R + ε) * R * (1 + f) := h2
        _ = h * (R + ε) * (1 + f) * R := by ring
    rwa [← hR_eq] at h3
  exact ⟨hf_le_ε_b, hδ_le_b, h1δ_ae_b⟩

/-- Bounds on `z = 1 - δ - h * σ`. -/
lemma k1_z_bounds {a h ε R σ τ δ w N_ D_ L_ z_val : ℝ}
    (ha : 0 < a) (ha_lt28 : a < 28) (hh : 0 < h) (hε_pos : 0 < ε) (hR_pos : 0 < R) (hR_lb : 1 < R)
    (hw_pos : 0 < w) (hz : z_val = 1 - δ - h * σ) (hδ : δ = h * τ) (hz_le1 : z_val ≤ 1)
    (hL_lb : R * D_ + (σ + τ) * w ≤ L_) (hL_ub : L_ ≤ R * D_ + ε * (R * N_ - D_))
    (hN_le_D_b : N_ ≤ D_) (hN_le_w : N_ ≤ w) (hR_ub_b : R < (22 : ℝ) / 10)
    (hε_ub_b : ε < (42 : ℝ) / 1000) (hR_eq : a * ε = h * (R + ε)) :
    (969 : ℝ) / 1000 < z_val ∧ z_val ≤ 1 := by
  refine ⟨?_, hz_le1⟩
  have hστ_le : σ + τ ≤ ε * (R - 1) := by
    have h1 : (σ + τ) * w ≤ ε * (R * N_ - D_) := by linarith only [hL_lb, hL_ub]
    have h2 : ε * (R * N_ - D_) ≤ ε * (R - 1) * w := by
      have h3 : R * N_ - D_ ≤ (R - 1) * N_ := by linarith only [hN_le_D_b]
      have h4 : (R - 1) * N_ ≤ (R - 1) * w := mul_le_mul_of_nonneg_left hN_le_w (by linarith only [hR_lb])
      nlinarith only [h3, h4, hε_pos]
    exact le_of_mul_le_mul_right (h1.trans h2) hw_pos
  have h1z_eq : 1 - z_val = h * (σ + τ) := by
    rw [hz, hδ]; ring
  have h1R_nn : 0 ≤ 1 - 1 / R := by have : 1 / R < 1 := (div_lt_one hR_pos).mpr hR_lb; linarith only [this]
  have h1R_lt : 1 - 1 / R < 1 - 1 / ((22 : ℝ) / 10) := by
    linarith only [div_lt_div_of_pos_left one_pos hR_pos hR_ub_b]
  have h_ae2 : a * ε ^ 2 < 28 * ((42 : ℝ) / 1000) ^ 2 := by
    have hε2 : ε ^ 2 < ((42 : ℝ) / 1000) ^ 2 := by nlinarith only [hε_ub_b, hε_pos]
    exact (mul_lt_mul_of_pos_left hε2 ha).trans (mul_lt_mul_of_pos_right ha_lt28 (by norm_num))
  have h1z_le : 1 - z_val ≤ a * ε ^ 2 * (1 - 1 / R) := by
    rw [h1z_eq]
    have h1 : h * (σ + τ) ≤ h * ε * (R - 1) := by nlinarith only [hστ_le, hh]
    have h2 : h * R ≤ a * ε := by rw [hR_eq]; nlinarith only [hh, hε_pos]
    have h3 : h * (R - 1) = (h * R) * (1 - 1 / R) := by field_simp [hR_pos.ne']
    calc h * (σ + τ) ≤ h * ε * (R - 1) := h1
      _ = (h * R) * ε * (1 - 1 / R) := by rw [show h * ε * (R - 1) = ε * (h * (R - 1)) by ring, h3]; ring
      _ ≤ (a * ε) * ε * (1 - 1 / R) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hε_pos.le) h1R_nn
      _ = a * ε ^ 2 * (1 - 1 / R) := by ring
  have h1z_lt : 1 - z_val < 28 * ((42 : ℝ) / 1000) ^ 2 * (1 - 1 / ((22 : ℝ) / 10)) := by
    have h1R_pos : 0 < 1 - 1 / R := by have : 1 / R < 1 := (div_lt_one hR_pos).mpr hR_lb; linarith only [this]
    exact h1z_le.trans_lt (mul_lt_mul h_ae2 h1R_lt.le h1R_pos (by norm_num))
  have hnum : 28 * ((42 : ℝ) / 1000) ^ 2 * (1 - 1 / ((22 : ℝ) / 10)) < (31 : ℝ) / 1000 := by norm_num
  linarith only [h1z_lt, hnum]

end Minimality.H29.WallK1Wrap
