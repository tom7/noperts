module

public import Minimality.Type29WallK1
public import Minimality.Type29WallQuadRow
public import Minimality.Type29WallA28

/-!
# Type 29: Root-wiring wrapper `wallK1_of` (`HT505b`, Astra `A198` §2)

Proves `WallK1.WallK1N N` (i.e. `N.h2 < 1` on the main side, off the two ties)
from the root-level hypotheses, connecting `WallQuadRow.wallQuadRow_of`,
`CoreRows`, `WallPerpV`, `WallBranchK1`, `WallAK`, `WallA28`, `WallGN`,
`WallUU`, `WallK2S`, `WallSZS`, `WallFar`, and `WallM` to
`WallK1.k1_eps_lt_01` → `WallK1.k1_bootstrap` → `WallK1.k1_needle_close`.

No `sorry`, no `native_decide`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

namespace Minimality.H29.WallK1Wrap

open Minimality.H29.WallK1
open Minimality.H29.WallQuadRow

/-- Derives `(29)` from `(28)` (`A198` §2b): minimizes over `b1 ∈ [0, Δ]` by log-concavity,
    rules out `b1 = Δ`, and weakens `Δ → 1` at `b1 = 0`. -/
lemma k1_eq29_of_eq28 {ε k R Δ b1 cA cL cR : ℝ}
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
      norm_num at *; linarith only [hl1, hl2, hl3]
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
private lemma k1_boot_band {a h ε R k Δ b1 f δ J : ℝ}
    (ha_pos : 0 < a) (ha_lt28 : a < 28) (hh_pos : 0 < h) (hh1 : h ≤ 1)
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

set_option maxHeartbeats 3000000 in
/-- **`wallK1_of`** (`HT505b`, `A198` §2): proves `WallK1.WallK1N N` (i.e. `N.h2 < 1`
    on the main side, off the two ties) from root-level hypotheses ONLY. -/
theorem wallK1_of {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x))
    (hD : StageGDomain N) (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N)
    (hOS : 1 ≤ N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) < N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)))
    (hGN : WallA185.WallGNN N)
    (hUU : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) +
        N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2)))
    (hK2S : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        N.h0 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧
          (N.h2 < 1 → N.h2 * N.b0 + N.h0 * -N.b2 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧ -N.a2 < -N.a0))
    (hSZS : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        1 ≤ N.h2 → N.h2 * -N.a0 - N.h0 * -N.a2 < N.h0 * N.s)
    (hFar : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        1 ≤ N.h2 → ((1 + -N.a2 - N.h2) * (N.h2 * N.b0 + N.h0 * -N.b2) + -N.b2 * (N.h2 * -N.a0 - N.h0 * -N.a2)) *
            (N.h0 * -N.a2 + -N.a0 * (1 - N.h2)) ≤
          (-N.a0 - N.h0) * ((1 + -N.a2 - N.h2) * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)) +
            -N.b2 * (N.h2 * -N.a0 - N.h0 * -N.a2)))
    (hδ_of : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        0 < 1 - N.b0 - (-N.a0 - N.h0) / (1 + -N.a2 - N.h2) * -N.b2)
    (hCR : CoreRows.CoreRowsN N)
    (hPV : PerpV.WallPerpVN N)
    (hBK1 : BranchK1.WallBranchK1N N)
    (hAK : WallAK.WallAKN N)
    (hA28 : WallA28.WallA28N N) :
    WallK1N N := by
  intro hs1 hq hJ htcse hm1ne
  by_contra hk_ge; push Not at hk_ge
  set a := -N.a0; set b := N.b0; set h := N.h0
  set c := -N.a2; set e := -N.b2; set k := N.h2
  set s := N.s; set t := N.t
  have H : Cvx a b h c e k s t := cvx_of N hD.ha2 hD.hb0
  have LtN : Lt N a b h c e k s t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hh1 : h ≤ 1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : h < k := Edge34.hk_of H hh1 hq
  have hha : h < a := hA.ha (by linarith only [hq]) hhk
  have ha_lt28 : a < 28 := hA28 hs1 hq hJ htcse hm1ne
  have hHM : k * b + h * e < a * e + b * c := by
    have := hMH hs1.le (by linarith) hhk; linarith [mul_comm b k]
  have hordS : (1 - t) * (k * a - h * c) < s * (k * b + h * e - k + h) := by
    have := hOS hs1.le hq hJ; linarith
  have hCP_raw := WallGN.CP_nonpos N hN hD.hOB LtN H hs1 ht hhk hha hHM hordS
  obtain ⟨hgn1, hgn2⟩ := hGN hs1 hq hJ
  have hK_gt_h : h < k * a - h * c := (hK2S hs1 hq hJ htcse hm1ne).1
  have hSZ : k * a - h * c < h * s := hSZS hs1 hq hJ htcse hm1ne hk_ge
  have hFar' := hFar hs1 hq hJ htcse hm1ne hk_ge
  have hOS' : (1 - t) * (k * a - h * c) < s * (h * (1 + e) - k * (1 - b)) :=
    hOS hs1.le hq hJ
  have hAK_pair := hAK hs1 hq hJ htcse hm1ne hk_ge
  have hAK' : a * (k - 1) < k * (1 - h) := hAK_pair.2
  have hh_lt1 : h < 1 := by
    have h1 : 0 ≤ a * (k - 1) := mul_nonneg H.ha.le (by linarith only [hk_ge])
    nlinarith only [hAK', h1, H.hk]
  -- Scaled A198 letters
  set g := g_of c k
  set ε := eps_of s
  set u := u_of c k s
  set C := u - ε
  set r := r_of a h s
  set R := R_of a h s
  set E := E_of c e k s
  set f := f_of c e k
  set δ := del_of a b h c e k
  set τ := tau_of a b h c e k
  set Δ := k * R - u
  set M := k * R - C
  set n := 1 - k
  set T := R - Δ
  set Hsc := 1 - δ + h * f
  set Hk := k * (1 - δ) + h * f
  set B0 := 1 - δ + f
  set S := (R + ε) / (1 + f - τ)
  set p0 := (1 + f - (t - E)) / (1 + ε)
  set lam1 := 1 + ε
  have hs1_pos : 0 < s - 1 := by linarith only [hs1]
  have hs1_ne : s - 1 ≠ 0 := hs1_pos.ne'
  have hε_pos : 0 < ε := by dsimp only [ε, eps_of]; positivity
  have hck : k < c := by
    have h1 : 0 < (s - 1) * e := mul_pos hs1_pos H.he
    have h2 : 0 < t * (c - k) := by linarith only [hgn1, h1]
    linarith only [pos_of_mul_pos_right h2 H.ht.le]
  have hg_pos : 0 < g := by dsimp only [g, g_of]; linarith only [hck]
  have h1ck_ne : 1 + c - k ≠ 0 := by linarith only [hck]
  have hu_pos : 0 < u := mul_pos hg_pos hε_pos
  have hC_pos : 0 < C := by
    dsimp only [C, u, ε, u_of, g_of, eps_of]
    have : (1 + c - k) * (1 / (s - 1)) - 1 / (s - 1) = (c - k) * (1 / (s - 1)) := by ring
    rw [this]; exact mul_pos (by linarith only [hck]) (by positivity)
  have hE_pos : 0 < E := div_pos H.he hu_pos
  have hf_pos : 0 < f := div_pos H.he hg_pos
  have hf_eq : f = ε * E := by
    dsimp only [f, E, ε, f_of, E_of, u_of, g_of, eps_of]; field_simp [h1ck_ne, hs1_ne]
  have hR_lb : 1 < R := by
    dsimp only [R, r, ε, R_of, r_of, eps_of]
    rw [one_lt_div H.hh, show (a - h) * (1 / (s - 1)) = (a - h) / (s - 1) by ring, lt_div_iff₀ hs1_pos]
    linarith only [hgn2]
  have hR_pos : 0 < R := by linarith only [hR_lb]
  have hR_eq : a * ε = h * (R + ε) := by
    dsimp only [R, r, ε, R_of, r_of, eps_of]; field_simp [H.hh.ne', hs1_ne]; ring
  have hJ_pos : 0 < t - E := by
    dsimp only [E, u, g, ε, E_of, u_of, g_of, eps_of]
    have hu' : 0 < (1 + c - k) * (1 / (s - 1)) := mul_pos hg_pos hε_pos
    rw [sub_pos, div_lt_iff₀ hu']
    have : t * ((1 + c - k) * (1 / (s - 1))) = (t * (c - k) + t) / (s - 1) := by
      field_simp [hs1_ne]; ring
    rw [this, lt_div_iff₀ hs1_pos]; linarith only [hgn1, H.ht]
  have hδ_pos : 0 < δ := by
    have := hδ_of hs1 hq hJ htcse hm1ne
    dsimp only [δ, del_of, g_of]
    have hmul : (a - h) * e / (1 + c - k) = (a - h) / (1 + c - k) * e := by ring
    linarith only [this, hmul]
  have hτ_pos : 0 < τ := div_pos hδ_pos H.hh
  have hΔ_pos : 0 < Δ := by
    have hK_eq : k * a - h * c = h * (1 + g * (k * R / u - 1)) := by
      dsimp only [R, r, u, g, ε, R_of, r_of, u_of, g_of, eps_of]
      field_simp [H.hh.ne', hs1_ne, h1ck_ne]; ring
    have hp1 : 0 < h * (g * (k * R / u - 1)) := by linarith only [hK_gt_h, hK_eq]
    have hp2 : 0 < k * R / u - 1 := pos_of_mul_pos_right (pos_of_mul_pos_right hp1 H.hh.le) hg_pos.le
    have hu_lt : u < k * R := (one_lt_div hu_pos).mp (by linarith only [hp2])
    dsimp only [Δ]; linarith only [hu_lt]
  have hΔ_lt1 : Δ < 1 := by
    have hSZ_eq : h * s - (k * a - h * c) = h * (s - 1) * (1 - Δ) := by
      dsimp only [Δ, R, r, u, g, ε, R_of, r_of, u_of, g_of, eps_of]
      field_simp [H.hh.ne', hs1_ne, h1ck_ne]; ring
    have hpos : 0 < h * (s - 1) * (1 - Δ) := by linarith only [hSZ, hSZ_eq]
    have : 0 < 1 - Δ := pos_of_mul_pos_right hpos (mul_pos H.hh hs1_pos).le
    linarith only [this]
  have hT_pos : 0 < T := by dsimp only [T]; linarith only [hR_lb, hΔ_lt1]
  have hM_pos : 0 < M := by dsimp only [M, C]; linarith only [hΔ_pos, hε_pos]
  have hτ_lt : τ < 1 + f := by
    have h1 : 0 < h * (1 + e) - k * (1 - b) :=
      pos_of_mul_pos_right (lt_of_le_of_lt (mul_nonneg (by linarith only [ht]) (by linarith only [hK_gt_h, H.hh])) hOS') H.hs.le
    have h2 : h * (1 + e) - k * (1 - b) = h * (1 - Δ * E - k * τ) := by
      dsimp only [Δ, R, r, u, g, ε, E, τ, δ, R_of, r_of, u_of, g_of, eps_of, E_of, tau_of, del_of]
      field_simp [H.hh.ne', hs1_ne, h1ck_ne]; ring
    have h3 : 0 < 1 - Δ * E - k * τ := pos_of_mul_pos_right (by linarith only [h1, h2]) H.hh.le
    have h4 : k * τ < 1 := by linarith only [h3, mul_pos hΔ_pos hE_pos]
    have h5 : τ < 1 := by nlinarith only [h4, hk_ge, hτ_pos]
    linarith only [h5, hf_pos]
  have hS_pos : 0 < S := div_pos (by linarith only [hR_pos, hε_pos]) (by linarith only [hτ_lt])
  have hp0_pos : 0 < p0 := by
    dsimp only [p0]; apply div_pos _ (by linarith only [hε_pos])
    have hE_lt1 : E < 1 := by linarith only [hJ_pos, ht]
    linarith only [ht, hf_pos, hE_pos]
  have hH_pos : 0 < Hsc := by
    have h1δ : 0 < 1 - δ := by
      dsimp only [δ, del_of, g_of]
      have : 0 < (a - h) * e / (1 + c - k) := div_pos (mul_pos (by linarith only [hha]) H.he) hg_pos
      linarith only [H.hb, this]
    dsimp only [Hsc]; linarith only [h1δ, mul_pos H.hh hf_pos]
  have hHk_ge_H : Hsc ≤ Hk := by
    have h1δ : 0 < 1 - δ := by
      dsimp only [δ, del_of, g_of]
      have : 0 < (a - h) * e / (1 + c - k) := div_pos (mul_pos (by linarith only [hha]) H.he) hg_pos
      linarith only [H.hb, this]
    dsimp only [Hsc, Hk]; nlinarith only [hk_ge, h1δ]
  have hHk_pos : 0 < Hk := lt_of_lt_of_le hH_pos hHk_ge_H
  have hH_lb : h * R * f / ε + h * f ≤ Hsc := by
    have h1 : h * R * f / ε = (a - h) * e / (1 + c - k) := by
      dsimp only [R, r, ε, f, R_of, r_of, eps_of, f_of, g_of]
      field_simp [H.hh.ne', hs1_ne, h1ck_ne]
    dsimp only [Hsc, δ, del_of, g_of]
    rw [h1]; linarith only [H.hb]
  -- Extract WallQuadRow: R* * ⟪F, P⟫ ≤ ⟪P, P⟫
  have hQR := wallQuadRow_of N hN hD ht hA hGN hUU hK2S
    (fun hs' hq' hJ' htc' hm1' => by
      have := hδ_of hs' hq' hJ' htc' hm1'
      dsimp only [del_of, g_of]
      linarith only [this, show (-N.a0 - N.h0) * -N.b2 / (1 + -N.a2 - N.h2) =
        (-N.a0 - N.h0) / (1 + -N.a2 - N.h2) * -N.b2 by ring])
    (fun _ _ _ _ _ => hh_lt1) hs1 hq hJ htcse hm1ne hτ_lt
  -- Geometry setup
  set YY := ⟪x 5 - x 1, x 5 - x 1⟫
  have hYY_pos : 0 < YY := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hYY_ne : YY ≠ 0 := hYY_pos.ne'
  set X := x 4 - x 1; set Y_v := x 5 - x 1; set Z := x 3 - x 1; set P := x 3 - x 4
  set ν := ⟪X, Y_v⟫ / YY; set v := ⟪Z, Y_v⟫ / YY; set w := v - ν
  set x_ := (s - 1) * ν + E
  set F := (s - 1) • X + E • Y_v
  set B := F - x_ • Y_v
  set H_ := P - w • Y_v
  set N0 := ⟪F, F⟫ / YY; set D0 := ⟪F, P⟫ / YY; set L0 := ⟪P, P⟫ / YY
  set N_ := ⟪B, B⟫ / YY; set D_ := ⟪B, H_⟫ / YY; set L_ := ⟪H_, H_⟫ / YY
  set σ := R * x_ - w
  set z_val := 1 - δ - h * σ
  have hnu_neg : ν < 0 := div_neg_of_neg_of_pos (hBK1 hs1 hq hJ htcse hm1ne hk_ge) hYY_pos
  have hXY : ⟪X, Y_v⟫ = ν * YY := (div_mul_cancel₀ _ hYY_ne).symm
  have hZY : ⟪Z, Y_v⟫ = v * YY := (div_mul_cancel₀ _ hYY_ne).symm
  have hYZ : ⟪Y_v, Z⟫ = v * YY := by rw [real_inner_comm]; exact hZY
  have hYX : ⟪Y_v, X⟫ = ν * YY := by rw [real_inner_comm]; exact hXY
  have hP_eq : Z - X = P := by dsimp only [P, Z, X]; module
  have hPY : ⟪P, Y_v⟫ = w * YY := by rw [← hP_eq, inner_sub_left, hZY, hXY]; dsimp only [w]; ring
  have hYP : ⟪Y_v, P⟫ = w * YY := by rw [real_inner_comm]; exact hPY
  have hFY : ⟪F, Y_v⟫ = x_ * YY := by
    dsimp only [F]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hXY,
      show ⟪Y_v, Y_v⟫ = YY from rfl]; dsimp only [x_]; ring
  have hBY : ⟪B, Y_v⟫ = 0 := by
    dsimp only [B]; rw [inner_sub_left, real_inner_smul_left, hFY, show ⟪Y_v, Y_v⟫ = YY from rfl]; ring
  have hYH : ⟪Y_v, H_⟫ = 0 := by
    dsimp only [H_]; rw [inner_sub_right, real_inner_smul_right, hYP, show ⟪Y_v, Y_v⟫ = YY from rfl]; ring
  have hHY : ⟪H_, Y_v⟫ = 0 := by rw [real_inner_comm]; exact hYH
  have hF_eq : F = B + x_ • Y_v := by dsimp only [B]; module
  have hP_H : P = H_ + w • Y_v := by dsimp only [H_]; module
  have hN0_eq : N0 = N_ + x_ ^ 2 := by
    dsimp only [N0, N_]
    have hYB : ⟪Y_v, B⟫ = 0 := by rw [real_inner_comm]; exact hBY
    have : ⟪F, F⟫ = ⟪B, B⟫ + x_ ^ 2 * YY := by
      conv_lhs => rw [hF_eq]
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hBY, hYB]; ring
    rw [this]; field_simp [hYY_ne]
  have hD0_eq : D0 = D_ + x_ * w := by
    dsimp only [D0, D_]
    have : ⟪F, P⟫ = ⟪B, H_⟫ + x_ * w * YY := by
      conv_lhs => rw [hF_eq, hP_H]
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hBY, hYH]; ring
    rw [this]; field_simp [hYY_ne]
  have hL0_eq : L0 = L_ + w ^ 2 := by
    dsimp only [L0, L_]
    have : ⟪P, P⟫ = ⟪H_, H_⟫ + w ^ 2 * YY := by
      conv_lhs => rw [hP_H]
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hHY, hYH]; ring
    rw [this]; field_simp [hYY_ne]
  -- Vector expressions for X, Z, A, O, Q in frame (F, P, Y_v)
  have hX_eq : X = ε • F - f • Y_v := by
    dsimp only [F]; rw [smul_add, smul_smul, smul_smul, hf_eq]
    have h1 : ε * (s - 1) = 1 := by dsimp only [ε, eps_of]; exact one_div_mul_cancel hs1_ne
    rw [h1, one_smul]; module
  have hZ_eq : Z = P + ε • F - f • Y_v := by
    have : Z = P + X := by dsimp only [P, Z, X]; module
    rw [this, hX_eq]; module
  have hA_eq : x 2 - x 1 = k • P - C • F - f • Y_v := by
    have hA0 : x 2 - x 1 = (-c) • X + (-e) • Y_v + k • Z := by
      dsimp only [X, Y_v, Z]; rw [N.x2, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
    rw [hA0, hX_eq, hZ_eq]
    have hcF : (-c + k) * ε = -C := by
      dsimp only [C, u, ε, u_of, g_of, eps_of]; ring
    have hcY : c * f - e - k * f = -f := by
      dsimp only [f, f_of, g_of]; field_simp [h1ck_ne]; ring
    calc (-c) • (ε • F - f • Y_v) + (-e) • Y_v + k • (P + ε • F - f • Y_v)
        = k • P + ((-c + k) * ε) • F + (c * f - e - k * f) • Y_v := by module
      _ = k • P - C • F - f • Y_v := by rw [hcF, hcY]; module
  have hO_eq : x 0 - x 1 = h • P - r • F + (1 - δ) • Y_v := by
    have hO0 : x 0 - x 1 = (-a) • X + b • Y_v + h • Z := by
      dsimp only [X, Y_v, Z]; rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
    rw [hO0, hX_eq, hZ_eq]
    have hrF : (-a + h) * ε = -r := by dsimp only [r, ε, r_of, eps_of]; ring
    have hδY : a * f + b - h * f = 1 - δ := by
      dsimp only [δ, f, del_of, f_of, g_of]; field_simp [h1ck_ne]; ring
    calc (-a) • (ε • F - f • Y_v) + b • Y_v + h • (P + ε • F - f • Y_v)
        = h • P + ((-a + h) * ε) • F + (a * f + b - h * f) • Y_v := by module
      _ = h • P - r • F + (1 - δ) • Y_v := by rw [hrF, hδY]; module
  have hQ_eq : x 6 - x 1 = lam1 • F + (t - E - f) • Y_v := by
    have hQ0 : x 6 - x 1 = s • X + t • Y_v := by
      dsimp only [X, Y_v]; rw [N.x6, N.x1, N.x4, N.x5]; simp only [nfP]; module
    rw [hQ0, hX_eq]
    have hsF : s * ε = lam1 := by dsimp only [lam1, ε, eps_of]; field_simp [hs1_ne]; ring
    have hsY : -s * f + t = t - E - f := by
      rw [hf_eq]; dsimp only [ε, eps_of]; field_simp [hs1_ne]; ring
    calc s • (ε • F - f • Y_v) + t • Y_v
        = (s * ε) • F + (-s * f + t) • Y_v := by module
      _ = lam1 • F + (t - E - f) • Y_v := by rw [hsF, hsY]
  have hV_eq : (1 / h) • ((x 0 - x 1) - (⟪x 0 - x 1, Y_v⟫ / YY) • Y_v) = P - R • F + σ • Y_v := by
    have hz_eq : ⟪x 0 - x 1, Y_v⟫ / YY = z_val := by
      rw [hO_eq, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_left, hPY, hFY, show ⟪Y_v, Y_v⟫ = YY from rfl]
      dsimp only [z_val, σ, R, r, R_of, r_of]; field_simp [hYY_ne, H.hh.ne']; ring
    rw [hz_eq, hO_eq]
    have h1 : r / h = R := rfl
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, z_val]
    dsimp only [R, r, R_of, r_of]; field_simp [H.hh.ne']; ring
  -- Unpack CoreRowsN, PerpV, OB6, CP_nonpos
  have hC_raw := hCR hs1 hq hJ htcse hm1ne
  dsimp only at hC_raw
  obtain ⟨hYT_raw, hUY_raw, hEP_raw, hOAP_raw, hAXn_raw, -, -, -, hDQ_raw, -, hZV_raw, hv_raw, -, hfar_raw⟩ := hC_raw
  have hPV_raw := hPV hs1 hq hJ htcse hm1ne
  dsimp only at hPV_raw
  obtain ⟨hXV_raw, hperp_raw, -⟩ := hPV_raw
  have hBC_raw : ⟪x 4 - x 6, x 5 - x 6⟫ ≤ 0 := hD.hOB.2.2
  -- Axial inequalities: x_ + J ≤ w ≤ R * x_, v ≤ b/a < 1/a, 0 < x_ < w ≤ Hsc / a
  have hax_ub : w ≤ R * x_ := by
    have hev : ⟪Y_v, TT x a h c e k⟫ = (h * g * w - (a - h) * (g * ν + e)) * YY := by
      unfold TT
      rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, hYZ, hYX, show ⟪Y_v, Y_v⟫ = YY from rfl]; dsimp only [w, g, g_of]; ring
    rw [hev] at hYT_raw
    have hle : h * g * w ≤ (a - h) * (g * ν + e) := by
      by_contra hc; push Not at hc; linarith only [hYT_raw, mul_pos (sub_pos.2 hc) hYY_pos]
    have hx_m : g * ν + e = u * x_ := by
      dsimp only [x_, u, g, E, ε, u_of, g_of, E_of, eps_of]; field_simp [hs1_ne, h1ck_ne]
    rw [hx_m] at hle
    have : h * (R * x_) = (a - h) * u * x_ / g := by
      dsimp only [R, r, u, g, ε, R_of, r_of, u_of, g_of, eps_of]; field_simp [H.hh.ne', hs1_ne, h1ck_ne]
    have hmul : h * w ≤ h * (R * x_) := by
      rw [this, le_div_iff₀ hg_pos]; linarith only [hle]
    exact le_of_mul_le_mul_left hmul H.hh
  have hax_lb : x_ + (t - E) ≤ w := by
    have eU : x 3 - x 6 = Z + (-s) • X + (-t) • Y_v := by
      dsimp only [Z, X, Y_v]; rw [N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; module
    have hev : ⟪x 3 - x 6, Y_v⟫ = (v - s * ν - t) * YY := by
      rw [eU, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          hZY, hXY, show ⟪Y_v, Y_v⟫ = YY from rfl]; ring
    rw [hev] at hUY_raw
    have hle : s * ν + t ≤ v := by
      by_contra hc; push Not at hc
      linarith only [hUY_raw, mul_neg_of_neg_of_pos (by linarith only [hc] : v - s * ν - t < 0) hYY_pos]
    have : x_ + (t - E) = w + (s * ν + t - v) := by dsimp only [x_, w]; ring
    linarith only [this, hle]
  have hx_pos : 0 < x_ := by
    have : t - E ≤ (R - 1) * x_ := by linarith only [hax_lb, hax_ub]
    exact pos_of_mul_pos_right (lt_of_lt_of_le hJ_pos this) (by linarith only [hR_lb])
  have hw_pos : 0 < w := by linarith only [hax_lb, hJ_pos, hx_pos]
  have hx_lt_w : x_ < w := by linarith only [hax_lb, hJ_pos]
  have hx_lb : w / R ≤ x_ := (div_le_iff₀ hR_pos).mpr (by linarith only [hax_ub])
  have hav_le : a * v ≤ b := by
    have : a * (v * YY) ≤ b * YY := by rwa [← hZY]
    exact le_of_mul_le_mul_right (by linarith only [this]) hYY_pos
  have hv_le : v ≤ 1 / a := by
    have h1 : b < 1 := by
      dsimp only [δ, del_of, g_of] at hδ_pos
      have : 0 < (a - h) * e / (1 + c - k) := div_pos (mul_pos (by linarith only [hha]) H.he) hg_pos
      linarith only [hδ_pos, this]
    rw [le_div_iff₀ H.ha]; linarith only [hav_le, h1]
  have hσ_nn : 0 ≤ σ := by dsimp only [σ]; linarith only [hax_ub]
  have hz_eq_val : z_val = 1 - δ - h * σ := rfl
  have hz_le1 : z_val ≤ 1 := by dsimp only [z_val]; nlinarith only [hδ_pos, H.hh, hσ_nn]
  have hw_ub : w ≤ 1 / a := by
    have h1 : z_val = b - (a - h) * v + a * w := by
      dsimp only [z_val, σ, R, r, δ, x_, w, ε, E, R_of, r_of, del_of, g_of, eps_of, E_of, u_of]
      field_simp [H.hh.ne', hs1_ne, h1ck_ne]; ring
    have h2 : 0 ≤ b - (a - h) * v := by
      rcases le_or_gt 0 v with hv_nn | hv_neg
      · nlinarith only [hav_le, H.hh, hv_nn]
      · nlinarith only [H.hb, hha, hv_neg]
    rw [le_div_iff₀ H.ha]; linarith only [h1, h2, hz_le1]
  -- Core Gram inequalities
  have hF_Y_raw : D0 ≥ p0 * w := by
    have hYQ : Y_v - (x 6 - x 1) = lam1 • (p0 • Y_v - F) := by
      rw [hQ_eq]
      have : 1 - (t - E - f) = lam1 * p0 := by
        dsimp only [p0, lam1]; field_simp [(by linarith only [hε_pos] : 1 + ε ≠ 0)]; ring
      calc Y_v - (lam1 • F + (t - E - f) • Y_v)
          = (1 - (t - E - f)) • Y_v - lam1 • F := by module
        _ = (lam1 * p0) • Y_v - lam1 • F := by rw [this]
        _ = lam1 • (p0 • Y_v - F) := by module
    have hCP' : ⟪Y_v - (x 6 - x 1), P⟫ ≤ 0 := by
      rw [show Y_v - (x 6 - x 1) = x 5 - x 6 by dsimp only [Y_v]; module]; exact hCP_raw
    rw [hYQ, real_inner_smul_left, inner_sub_left, real_inner_smul_left, hYP] at hCP'
    have hle : p0 * w * YY - ⟪F, P⟫ ≤ 0 := by
      by_contra hc; push Not at hc
      linarith only [hCP', mul_pos (show 0 < lam1 by dsimp only [lam1]; linarith only [hε_pos]) hc]
    have hdiv := div_le_div_of_nonneg_right (show p0 * w * YY ≤ ⟪F, P⟫ by linarith only [hle]) hYY_pos.le
    rw [mul_div_cancel_right₀ _ hYY_ne] at hdiv; exact hdiv
  have hN0_le : N0 ≤ p0 * w := by
    have hXQ : x 4 - x 6 = -F - (t - E) • Y_v := by
      have : x 4 - x 6 = X - (x 6 - x 1) := by dsimp only [X]; module
      rw [this, hX_eq, hQ_eq]
      have h1 : ε - lam1 = -1 := by dsimp only [lam1]; ring
      have h2 : -f - (t - E - f) = -(t - E) := by ring
      calc ε • F - f • Y_v - (lam1 • F + (t - E - f) • Y_v)
          = (ε - lam1) • F + (-f - (t - E - f)) • Y_v := by module
        _ = -F - (t - E) • Y_v := by rw [h1, h2]; module
    have hYQ : x 5 - x 6 = lam1 • (p0 • Y_v - F) := by
      rw [show x 5 - x 6 = Y_v - (x 6 - x 1) by dsimp only [Y_v]; module, hQ_eq]
      have : 1 - (t - E - f) = lam1 * p0 := by
        dsimp only [p0, lam1]; field_simp [(by linarith only [hε_pos] : 1 + ε ≠ 0)]; ring
      calc Y_v - (lam1 • F + (t - E - f) • Y_v)
          = (1 - (t - E - f)) • Y_v - lam1 • F := by module
        _ = (lam1 * p0) • Y_v - lam1 • F := by rw [this]
        _ = lam1 • (p0 • Y_v - F) := by module
    have hYF : ⟪Y_v, F⟫ = x_ * YY := by rw [real_inner_comm]; exact hFY
    have h_ex : ⟪-F - (t - E) • Y_v, lam1 • (p0 • Y_v - F)⟫ =
        lam1 * (⟪F, F⟫ - ((p0 - (t - E)) * x_ + p0 * (t - E)) * YY) := by
      calc ⟪-F - (t - E) • Y_v, lam1 • (p0 • Y_v - F)⟫
          = lam1 * (⟪-F - (t - E) • Y_v, p0 • Y_v⟫ - ⟪-F - (t - E) • Y_v, F⟫) := by
            rw [real_inner_smul_right, inner_sub_right]
        _ = lam1 * (p0 * (-⟪F, Y_v⟫ - (t - E) * YY) - (-⟪F, F⟫ - (t - E) * ⟪Y_v, F⟫)) := by
            rw [real_inner_smul_right,
                show ⟪-F - (t - E) • Y_v, Y_v⟫ = -⟪F, Y_v⟫ - (t - E) * YY by
                  rw [inner_sub_left, inner_neg_left, real_inner_smul_left],
                show ⟪-F - (t - E) • Y_v, F⟫ = -⟪F, F⟫ - (t - E) * ⟪Y_v, F⟫ by
                  rw [inner_sub_left, inner_neg_left, real_inner_smul_left]]
        _ = lam1 * (⟪F, F⟫ - ((p0 - (t - E)) * x_ + p0 * (t - E)) * YY) := by
            rw [hFY, hYF]; change lam1 * (p0 * (-(x_ * YY) - (t - E) * YY) - (-⟪F, F⟫ - (t - E) * (x_ * YY))) = _; ring
    rw [hXQ, hYQ, h_ex] at hBC_raw
    have hle : ⟪F, F⟫ ≤ ((p0 - (t - E)) * x_ + p0 * (t - E)) * YY := by
      have h1 : lam1 * (⟪F, F⟫ - ((p0 - (t - E)) * x_ + p0 * (t - E)) * YY) ≤ 0 := by linarith only [hBC_raw]
      have : ⟪F, F⟫ - ((p0 - (t - E)) * x_ + p0 * (t - E)) * YY ≤ 0 := by
        by_contra hc; push Not at hc
        linarith only [h1, mul_pos (show 0 < lam1 by dsimp only [lam1]; linarith only [hε_pos]) hc]
      linarith only [this]
    have hdiv := div_le_div_of_nonneg_right hle hYY_pos.le
    rw [mul_div_cancel_right₀ _ hYY_ne] at hdiv
    have hstep : (p0 - (t - E)) * x_ + p0 * (t - E) ≤ p0 * w := by
      have hJ_le_w : t - E ≤ w := by linarith only [hax_lb, hx_pos]
      rcases le_or_gt 0 (p0 - (t - E)) with hpos_p | hneg_p
      · have h1 : (p0 - (t - E)) * x_ ≤ (p0 - (t - E)) * (w - (t - E)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hax_lb]) hpos_p
        nlinarith only [h1, hJ_pos, hJ_le_w]
      · have h1 : (p0 - (t - E)) * x_ < 0 := mul_neg_of_neg_of_pos hneg_p hx_pos
        nlinarith only [h1, hp0_pos, hJ_le_w]
    dsimp only [N0]; exact hdiv.trans hstep
  have hB_ne : B ≠ 0 := by
    intro hB0
    have hX_par : X = ν • Y_v := by
      have h1 : F = x_ • Y_v := sub_eq_zero.mp hB0
      rw [hX_eq, h1, smul_smul, ← sub_smul]
      congr 1; rw [hf_eq]; dsimp only [x_, ε, eps_of]; field_simp [hs1_ne]; ring
    have hdet0 : det3 N.E₁ N.E₂ N.E₃ = 0 := by
      have hXE : X = N.E₁ := by dsimp only [X]; rw [N.x4, N.x1]; simp only [nfP]; module
      have hYE : Y_v = N.E₂ := by dsimp only [Y_v]; rw [N.x5, N.x1]; simp only [nfP]; module
      rw [← hXE, ← hYE, hX_par]
      simp only [det3, cross, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
        star_trivial, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    exact N.hD hdet0
  have hN_pos : 0 < N_ := div_pos (real_inner_self_pos.2 hB_ne) hYY_pos
  have hD0_pos : 0 < D0 := lt_of_lt_of_le (mul_pos hp0_pos hw_pos) hF_Y_raw
  have hN0_pos : 0 < N0 := by rw [hN0_eq]; exact add_pos_of_pos_of_nonneg hN_pos (sq_nonneg x_)
  have hN0_le_D0 : N0 ≤ D0 := hN0_le.trans hF_Y_raw
  have hD0_le_p0 : D0 ≥ p0 * w := hF_Y_raw
  -- Z.V ≤ 0 and (O - Y).P ≥ 0 give L bounds (5)
  have hL_ub : L_ ≤ R * D_ + ε * (R * N_ - D_) := by
    have hYF : ⟪Y_v, F⟫ = x_ * YY := by rw [real_inner_comm]; exact hFY
    have hF_lin : ∀ α β γ : ℝ, ⟪F, α • P + β • F + γ • Y_v⟫ = α * ⟪F, P⟫ + β * ⟪F, F⟫ + γ * x_ * YY := by
      intro α β γ
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, hFY]; ring
    have hP_lin : ∀ α β γ : ℝ, ⟪P, α • P + β • F + γ • Y_v⟫ = α * ⟪P, P⟫ + β * ⟪F, P⟫ + γ * w * YY := by
      intro α β γ
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_comm P F, hPY]; ring
    have hY_lin : ∀ α β γ : ℝ, ⟪Y_v, α • P + β • F + γ • Y_v⟫ = (α * w + β * x_ + γ) * YY := by
      intro α β γ
      have hYF : ⟪Y_v, F⟫ = x_ * YY := by rw [real_inner_comm]; exact hFY
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, hYP, hYF, show ⟪Y_v, Y_v⟫ = YY from rfl]; ring
    have h1 : ⟪Z, (1 : ℝ) • P + (-R) • F + σ • Y_v⟫ ≤ 0 := by
      have : (1 : ℝ) • P + (-R) • F + σ • Y_v = P - R • F + σ • Y_v := by module
      rw [this, ← hV_eq]; exact hZV_raw
    have hexp : ⟪Z, (1 : ℝ) • P + (-R) • F + σ • Y_v⟫ =
        ⟪P, P⟫ - R * ⟪F, P⟫ + ε * (⟪F, P⟫ - R * ⟪F, F⟫) + σ * (w + ε * x_) * YY := by
      rw [hZ_eq, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          hP_lin, hF_lin, hY_lin]
      dsimp only [σ]; ring
    rw [hexp] at h1
    have hdiv := div_le_div_of_nonneg_right h1 hYY_pos.le
    rw [zero_div] at hdiv
    have h2 : L0 - R * D0 + ε * (D0 - R * N0) + σ * (w + ε * x_) ≤ 0 := by
      have h3 : (⟪P, P⟫ - R * ⟪F, P⟫ + ε * (⟪F, P⟫ - R * ⟪F, F⟫) + σ * (w + ε * x_) * YY) / YY =
          L0 - R * D0 + ε * (D0 - R * N0) + σ * (w + ε * x_) := by
        dsimp only [L0, D0, N0]; field_simp [hYY_ne]
      linarith only [hdiv, h3]
    rw [hL0_eq, hD0_eq, hN0_eq] at h2
    have h3 : w ^ 2 - R * (x_ * w) + ε * (x_ * w - R * x_ ^ 2) + σ * (w + ε * x_) = 0 := by
      dsimp only [σ]; ring
    linarith only [h2, h3]
  have hL_lb : R * D_ + (σ + τ) * w ≤ L_ := by
    have h1 : 0 ≤ ⟪(x 0 - x 1) - Y_v, P⟫ := by
      rw [show (x 0 - x 1) - Y_v = x 0 - x 5 by dsimp only [Y_v]; module]; exact hEP_raw
    rw [hO_eq, inner_sub_left, inner_add_left, inner_sub_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, hYP] at h1
    have hdiv := div_le_div_of_nonneg_right h1 hYY_pos.le
    rw [zero_div] at hdiv
    have h2 : 0 ≤ h * L0 - r * D0 - δ * w := by
      dsimp only [L0, D0]
      have h3 : (h * ⟪P, P⟫ - r * ⟪F, P⟫ + (1 - δ) * (w * YY) - w * YY) / YY =
          h * (⟪P, P⟫ / YY) - r * (⟪F, P⟫ / YY) - δ * w := by
        field_simp [hYY_ne]; ring
      linarith only [hdiv, h3]
    have h3 : R * D0 + τ * w ≤ L0 := by
      have hmul : h * (R * D0 + τ * w) ≤ h * L0 := by
        have : h * (R * D0 + τ * w) = r * D0 + δ * w := by
          dsimp only [R, r, τ, δ, R_of, r_of, tau_of, del_of]; field_simp [H.hh.ne']
        linarith only [h2, this]
      exact le_of_mul_le_mul_left hmul H.hh
    rw [hL0_eq, hD0_eq] at h3
    have h4 : R * (x_ * w) - w ^ 2 = σ * w := by dsimp only [σ]; ring
    linarith only [h3, h4]
  have hD_le_RN : D_ ≤ R * N_ := by
    have : 0 ≤ ε * (R * N_ - D_) := by linarith only [hL_lb, hL_ub, mul_nonneg (by linarith only [hσ_nn, hτ_pos] : 0 ≤ σ + τ) hw_pos.le]
    have : 0 ≤ R * N_ - D_ := nonneg_of_mul_nonneg_right this hε_pos
    linarith only [this]
  have hRN0_D0_pos : 0 < R * N0 - D0 := by
    have h1 : ⟪X, (1 : ℝ) • P + (-R) • F + σ • Y_v⟫ < 0 := by
      have : (1 : ℝ) • P + (-R) • F + σ • Y_v = P - R • F + σ • Y_v := by module
      rw [this, ← hV_eq]; exact hXV_raw
    have hF_lin : ∀ α β γ : ℝ, ⟪F, α • P + β • F + γ • Y_v⟫ = α * ⟪F, P⟫ + β * ⟪F, F⟫ + γ * x_ * YY := by
      intro α β γ
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, hFY]; ring
    have hY_lin : ∀ α β γ : ℝ, ⟪Y_v, α • P + β • F + γ • Y_v⟫ = (α * w + β * x_ + γ) * YY := by
      intro α β γ
      have hYF : ⟪Y_v, F⟫ = x_ * YY := by rw [real_inner_comm]; exact hFY
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, hYP, hYF, show ⟪Y_v, Y_v⟫ = YY from rfl]; ring
    have hexp : ⟪X, (1 : ℝ) • P + (-R) • F + σ • Y_v⟫ =
        ε * (⟪F, P⟫ - R * ⟪F, F⟫ + σ * x_ * YY) := by
      rw [hX_eq, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hF_lin, hY_lin]
      dsimp only [σ]; ring
    rw [hexp] at h1
    have hdiv := div_lt_div_of_pos_right h1 hYY_pos
    rw [zero_div] at hdiv
    have h2 : ε * (D0 - R * N0) < 0 := by
      have h3 : ε * (⟪F, P⟫ - R * ⟪F, F⟫ + σ * x_ * YY) / YY =
          ε * (D0 - R * N0 + σ * x_) := by
        dsimp only [D0, N0]; field_simp [hYY_ne]
      have h4 : ε * (D0 - R * N0 + σ * x_) < 0 := by linarith only [hdiv, h3]
      have : 0 ≤ ε * (σ * x_) := mul_nonneg hε_pos.le (mul_nonneg hσ_nn hx_pos.le)
      linarith only [h4, this]
    have : D0 - R * N0 < 0 := by
      by_contra hc; push Not at hc; linarith only [h2, mul_nonneg hε_pos.le hc]
    linarith only [this]
  have hN_le_w : N_ ≤ w := by
    have h1 : ⟪Y_v - (x 6 - x 1), P⟫ ≤ 0 := by
      rw [show Y_v - (x 6 - x 1) = x 5 - x 6 by dsimp only [Y_v]; module]; exact hCP_raw
    have hCY : 1 - (⟪x 6 - x 1, Y_v⟫ / YY) < lam1 := by
      have hQY : ⟪x 6 - x 1, Y_v⟫ / YY = s * ν + t := by
        have hQ0 : x 6 - x 1 = s • X + t • Y_v := by
          dsimp only [X, Y_v]; rw [N.x6, N.x1, N.x4, N.x5]; simp only [nfP]; module
        rw [hQ0, inner_add_left, real_inner_smul_left, real_inner_smul_left, hXY,
            show ⟪Y_v, Y_v⟫ = YY from rfl]; field_simp [hYY_ne]
      have hν_lb : -ε ≤ ν := by
        have h1' : -E ≤ (s - 1) * ν := by dsimp only [x_] at hx_pos; linarith only [hx_pos]
        have hE_lt1 : E < 1 := by linarith only [hJ_pos, ht]
        have hmul := mul_le_mul_of_nonneg_left h1' (show 0 ≤ ε by exact hε_pos.le)
        have hs' : ε * ((s - 1) * ν) = ν := by dsimp only [ε, eps_of]; field_simp [hs1_ne]
        have : -ε * E ≤ ν := by linarith only [hmul, hs', hf_eq]
        nlinarith only [this, hE_lt1, hε_pos]
      rw [hQY]; dsimp only [lam1]
      have : s * ν + t = (t - E) + x_ + ν := by dsimp only [x_]; ring
      linarith only [this, hJ_pos, hx_pos, hν_lb]
    have h2 : lam1 * N_ ≤ w * (1 - ⟪x 6 - x 1, Y_v⟫ / YY) := by
      have hBC := hBC_raw
      have hYB : ⟪Y_v, B⟫ = 0 := by rw [real_inner_comm]; exact hBY
      have hQY_eq : ⟪x 6 - x 1, Y_v⟫ / YY = lam1 * x_ + (t - E - f) := by
        rw [hQ_eq, hF_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            inner_add_left, real_inner_smul_left, hBY, show ⟪Y_v, Y_v⟫ = YY from rfl]
        field_simp [hYY_ne]; ring
      have hXQ' : x 4 - x 6 = -B + (-(x_ + (t - E))) • Y_v := by
        have : x 4 - x 6 = X - (x 6 - x 1) := by dsimp only [X]; module
        rw [this, hX_eq, hQ_eq, hF_eq]
        have h1' : ε - lam1 = -1 := by dsimp only [lam1]; ring
        have h2' : -f - (t - E - f) = -(t - E) := by ring
        calc ε • (B + x_ • Y_v) - f • Y_v - (lam1 • (B + x_ • Y_v) + (t - E - f) • Y_v)
            = (ε - lam1) • B + ((ε - lam1) * x_ + (-f - (t - E - f))) • Y_v := by module
          _ = -B + (-(x_ + (t - E))) • Y_v := by rw [h1', h2']; module
      have hYQ' : x 5 - x 6 = (-lam1) • B + (1 - ⟪x 6 - x 1, Y_v⟫ / YY) • Y_v := by
        have : x 5 - x 6 = Y_v - (x 6 - x 1) := by dsimp only [Y_v]; module
        rw [this, hQY_eq, hQ_eq, hF_eq]; module
      have hexp : ⟪-B + (-(x_ + (t - E))) • Y_v, (-lam1) • B + (1 - ⟪x 6 - x 1, Y_v⟫ / YY) • Y_v⟫ =
          lam1 * ⟪B, B⟫ - (x_ + (t - E)) * (1 - ⟪x 6 - x 1, Y_v⟫ / YY) * YY := by
        rw [inner_add_left, inner_add_right, inner_add_right, inner_neg_left,
            real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
            real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, inner_neg_left,
            hBY, hYB, show ⟪Y_v, Y_v⟫ = YY from rfl]; ring
      rw [hXQ', hYQ', hexp] at hBC
      have hdiv := div_le_div_of_nonneg_right hBC hYY_pos.le
      rw [zero_div] at hdiv
      have h3 : lam1 * N_ ≤ (x_ + (t - E)) * (1 - ⟪x 6 - x 1, Y_v⟫ / YY) := by
        dsimp only [N_]
        have : (lam1 * ⟪B, B⟫ - (x_ + (t - E)) * (1 - ⟪x 6 - x 1, Y_v⟫ / YY) * YY) / YY =
            lam1 * (⟪B, B⟫ / YY) - (x_ + (t - E)) * (1 - ⟪x 6 - x 1, Y_v⟫ / YY) := by
          field_simp [hYY_ne]
        linarith only [hdiv, this]
      have h1Q_nn : 0 ≤ 1 - ⟪x 6 - x 1, Y_v⟫ / YY := by
        have hQY_eq2 : ⟪x 6 - x 1, Y_v⟫ / YY = s * ν + t := by
          have hQ0 : x 6 - x 1 = s • X + t • Y_v := by
            dsimp only [X, Y_v]; rw [N.x6, N.x1, N.x4, N.x5]; simp only [nfP]; module
          rw [hQ0, inner_add_left, real_inner_smul_left, real_inner_smul_left, hXY,
              show ⟪Y_v, Y_v⟫ = YY from rfl]; field_simp [hYY_ne]
        rw [hQY_eq2]; nlinarith only [H.hs, hnu_neg, ht]
      exact h3.trans (mul_le_mul_of_nonneg_right hax_lb h1Q_nn)
    have hlam_p : 0 < lam1 := by dsimp only [lam1]; linarith only [hε_pos]
    have : lam1 * N_ ≤ lam1 * w := h2.trans (by linarith only [mul_le_mul_of_nonneg_left hCY.le hw_pos.le])
    exact le_of_mul_le_mul_left this hlam_p
  -- DQ row (9), (O-A).P (10), moving row (12), far row (2)
  have hDQ : Hk * (u * x_ + n * w) ≤ h * M * (u * N0 + n * D0) := by
    have hAZ : x 2 - x 3 = (-u) • F - n • P := by
      rw [show x 2 - x 3 = (x 2 - x 1) - Z by dsimp only [Z]; module, hA_eq, hZ_eq]
      have h1 : k - 1 = -n := by dsimp only [n]; ring
      have h2 : -C - ε = -u := by dsimp only [C]; ring
      calc k • P - C • F - f • Y_v - (P + ε • F - f • Y_v)
          = (-C - ε) • F + (k - 1) • P := by module
        _ = (-u) • F - n • P := by rw [h1, h2]; module
    have hQ_vec : QQ x h k = (-h * M) • F + Hk • Y_v := by
      unfold QQ
      rw [show x 0 - x 1 = h • P - r • F + (1 - δ) • Y_v from hO_eq,
          show x 2 - x 1 = k • P - C • F - f • Y_v from hA_eq]
      have h1 : k * (-r) - h * (-C) = -h * M := by
        dsimp only [M, R, r, R_of, r_of]; field_simp [H.hh.ne']; ring
      have h2 : k * (1 - δ) - h * (-f) = Hk := by dsimp only [Hk]; ring
      calc k • (h • P - r • F + (1 - δ) • Y_v) - h • (k • P - C • F - f • Y_v)
          = (k * (-r) - h * (-C)) • F + (k * (1 - δ) - h * (-f)) • Y_v := by module
        _ = (-h * M) • F + Hk • Y_v := by rw [h1, h2]
    have hF_lin : ∀ β γ : ℝ, ⟪F, β • F + γ • Y_v⟫ = β * ⟪F, F⟫ + γ * x_ * YY := by
      intro β γ; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hFY]; ring
    have hP_lin : ∀ β γ : ℝ, ⟪P, β • F + γ • Y_v⟫ = β * ⟪F, P⟫ + γ * w * YY := by
      intro β γ; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm P F, hPY]; ring
    rw [hAZ, hQ_vec, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hF_lin, hP_lin] at hDQ_raw
    have hdiv := div_le_div_of_nonneg_right hDQ_raw hYY_pos.le
    rw [zero_div] at hdiv
    have h3 : ((-u) * (-h * M * ⟪F, F⟫ + Hk * x_ * YY) - n * (-h * M * ⟪F, P⟫ + Hk * w * YY)) / YY =
        h * M * (u * N0 + n * D0) - Hk * (u * x_ + n * w) := by
      dsimp only [N0, D0]; field_simp [hYY_ne]; ring
    linarith only [hdiv, h3]
  have hOAP_proj : (r - C) * D_ + (k - h) * L_ ≤ (z_val - (k * w - C * x_ - f)) * w := by
    rw [show x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) by module, hO_eq, hA_eq] at hOAP_raw
    rw [show (h • P - r • F + (1 - δ) • Y_v) - (k • P - C • F - f • Y_v) =
        (-(k - h)) • P + (-(r - C)) • F + (1 - δ + f) • Y_v by module,
        inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, hYP] at hOAP_raw
    have hdiv := div_le_div_of_nonneg_right hOAP_raw hYY_pos.le
    rw [zero_div] at hdiv
    have h2 : (r - C) * D0 + (k - h) * L0 ≤ B0 * w := by
      dsimp only [D0, L0, B0]
      have h3 : (-(k - h) * ⟪P, P⟫ + -(r - C) * ⟪F, P⟫ + (1 - δ + f) * (w * YY)) / YY =
          B0 * w - ((r - C) * (⟪F, P⟫ / YY) + (k - h) * (⟪P, P⟫ / YY)) := by
        dsimp only [B0]; field_simp [hYY_ne]; ring
      linarith only [hdiv, h3]
    rw [hD0_eq, hL0_eq] at h2
    have hid : B0 * w - ((r - C) * (x_ * w) + (k - h) * w ^ 2) = (z_val - (k * w - C * x_ - f)) * w := by
      dsimp only [B0, z_val, σ, R, r, R_of, r_of]; field_simp [H.hh.ne']; ring
    linarith only [h2, hid]
  have hMp : M * (D0 / w) ≤ B0 := by
    rw [show x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) by module, hO_eq, hA_eq] at hOAP_raw
    rw [show (h • P - r • F + (1 - δ) • Y_v) - (k • P - C • F - f • Y_v) =
        (-(k - h)) • P + (-(r - C)) • F + (1 - δ + f) • Y_v by module,
        inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, hYP] at hOAP_raw
    have hdiv := div_le_div_of_nonneg_right hOAP_raw hYY_pos.le
    rw [zero_div] at hdiv
    have h2 : (r - C) * D0 + (k - h) * L0 ≤ B0 * w := by
      dsimp only [D0, L0, B0]
      have h3 : (-(k - h) * ⟪P, P⟫ + -(r - C) * ⟪F, P⟫ + (1 - δ + f) * (w * YY)) / YY =
          B0 * w - ((r - C) * (⟪F, P⟫ / YY) + (k - h) * (⟪P, P⟫ / YY)) := by
        dsimp only [B0]; field_simp [hYY_ne]; ring
      linarith only [hdiv, h3]
    have h3 : R * D0 ≤ L0 := by
      have : R * D0 ≤ R * D0 + τ * w := le_add_of_nonneg_right (mul_nonneg hτ_pos.le hw_pos.le)
      have h1 : R * D0 + τ * w ≤ L0 := by
        rw [hL0_eq, hD0_eq]
        have h4 : R * (x_ * w) - w ^ 2 = σ * w := by dsimp only [σ]; ring
        linarith only [hL_lb, h4]
      exact this.trans h1
    have h4 : M * D0 ≤ B0 * w := by
      have h5 : (r - C) * D0 + (k - h) * (R * D0) ≤ (r - C) * D0 + (k - h) * L0 := by
        have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ k - h by linarith only [hhk])
        linarith only [this]
      have h6 : (r - C) * D0 + (k - h) * (R * D0) = M * D0 := by
        dsimp only [M, R, r, R_of, r_of]; field_simp [H.hh.ne']; ring
      linarith only [h2, h5, h6]
    have : M * (D0 / w) = M * D0 / w := by ring
    rw [this]; exact (div_le_iff₀ hw_pos).mpr h4
  have hζ_le_j : x_ / w ≤ N0 / D0 := by
    have hB0_lt : h * B0 < Hk := by
      dsimp only [B0, Hk]
      have h1δ : 0 < 1 - δ := by
        dsimp only [δ, del_of, g_of]
        have : 0 < (a - h) * e / (1 + c - k) := div_pos (mul_pos (by linarith only [hha]) H.he) hg_pos
        linarith only [H.hb, this]
      nlinarith only [hh_lt1, hk_ge, h1δ, hf_pos]
    by_contra hc; push Not at hc
    set ζ := x_ / w; set j := N0 / D0
    have h1 : Hk * (u * ζ + n) ≤ h * M * (D0 / w) * (u * j + n) := by
      have hdiv := div_le_div_of_nonneg_right hDQ hw_pos.le
      have hL : Hk * (u * x_ + n * w) / w = Hk * (u * ζ + n) := by dsimp only [ζ]; field_simp [hw_pos.ne']
      have hRr : h * M * (u * N0 + n * D0) / w = h * M * (D0 / w) * (u * j + n) := by
        dsimp only [j]; field_simp [hw_pos.ne', hD0_pos.ne']
      linarith only [hdiv, hL, hRr]
    have h2 : Hk * (u * ζ + n) ≤ h * B0 * (u * j + n) := by
      have hj_nn : 0 ≤ u * j + n := by
        have hζ_lb : 1 / R ≤ ζ := by
          dsimp only [ζ]; rw [div_le_div_iff₀ hR_pos hw_pos, one_mul]
          exact (div_le_iff₀ hR_pos).mp hx_lb |> fun hh' => by linarith only [hh']
        have h0 : 0 < u * (1 / R) + n := by
          have : u * (1 / R) + n = T / R := by dsimp only [T, Δ, n]; field_simp [hR_pos.ne']; ring
          rw [this]; exact div_pos hT_pos hR_pos
        by_contra hneg; push Not at hneg
        have : 0 < Hk * (u * ζ + n) := mul_pos hHk_pos (by nlinarith only [h0, hζ_lb, hu_pos])
        have : h * M * (D0 / w) * (u * j + n) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
          (mul_pos (mul_pos H.hh hM_pos) (div_pos hD0_pos hw_pos)).le hneg.le
        linarith only [h1, this, ‹0 < Hk * (u * ζ + n)›]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMp H.hh.le) hj_nn
      linarith only [h1, this]
    have h3 : h * B0 * (u * j + n) < Hk * (u * j + n) := by
      have hpos : 0 < u * j + n := by
        have hζ_lb : 1 / R ≤ ζ := by
          dsimp only [ζ]; rw [div_le_div_iff₀ hR_pos hw_pos, one_mul]
          exact (div_le_iff₀ hR_pos).mp hx_lb |> fun hh' => by linarith only [hh']
        have h0 : 0 < u * (1 / R) + n := by
          have : u * (1 / R) + n = T / R := by dsimp only [T, Δ, n]; field_simp [hR_pos.ne']; ring
          rw [this]; exact div_pos hT_pos hR_pos
        have hpos1 : 0 < Hk * (u * ζ + n) := mul_pos hHk_pos (by nlinarith only [h0, hζ_lb, hu_pos])
        exact pos_of_mul_pos_right (lt_of_lt_of_le hpos1 h1)
          (mul_pos (mul_pos H.hh hM_pos) (div_pos hD0_pos hw_pos)).le
      exact mul_lt_mul_of_pos_right hB0_lt hpos
    have : Hk * (u * j + n) < Hk * (u * ζ + n) := mul_lt_mul_of_pos_left (by nlinarith only [hc, hu_pos]) hHk_pos
    linarith only [h2, h3, this]
  have hfar : u * N0 ≤ k * D0 := by
    have hF_cr : g • X + e • Y_v = u • F := by
      dsimp only [F, u, g, E, ε, u_of, g_of, E_of, eps_of]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hs1_ne, h1ck_ne]
    have hf1 := hfar_raw hk_ge
    change ⟪g • X + e • Y_v, g • X + e • Y_v⟫ ≤ k * ⟪g • X + e • Y_v, P⟫ at hf1
    rw [hF_cr, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left] at hf1
    have hdiv := div_le_div_of_nonneg_right hf1 hYY_pos.le
    have hL : u * (u * ⟪F, F⟫) / YY = u ^ 2 * N0 := by dsimp only [N0]; ring
    have hRr : k * (u * ⟪F, P⟫) / YY = u * (k * D0) := by dsimp only [D0]; ring
    have hmul : u * (u * N0) ≤ u * (k * D0) := by linarith only [hdiv, hL, hRr]
    exact le_of_mul_le_mul_left hmul hu_pos
  have hfar_proj : u * N_ ≤ k * D_ + x_ * (k * w - u * x_) := by
    rw [hN0_eq, hD0_eq] at hfar; linarith only [hfar]
  have hmov_raw : ⟪x 2 - x 1, X⟫ ≤ 0 := by
    apply hAXn_raw
    have hXY_eq : ⟪X, Y_v⟫ = ν * YY := hXY
    rw [hXY_eq]; exact mul_nonpos_of_nonpos_of_nonneg hnu_neg.le hYY_pos.le
  have hAX_exp : ⟪x 2 - x 1, X⟫ = (ε * (k * D0 - C * N0) - f * (k * w - (u - 2 * ε) * x_ - f)) * YY := by
    have hF_lin : ⟪F, ε • F - f • Y_v⟫ = ε * ⟪F, F⟫ - f * x_ * YY := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hFY]; ring
    have hP_lin : ⟪P, ε • F - f • Y_v⟫ = ε * ⟪F, P⟫ - f * w * YY := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm P F, hPY]; ring
    have hY_lin : ⟪Y_v, ε • F - f • Y_v⟫ = (ε * x_ - f) * YY := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          show ⟪Y_v, F⟫ = x_ * YY by rw [real_inner_comm]; exact hFY,
          show ⟪Y_v, Y_v⟫ = YY from rfl]; ring
    have hA_exp : ⟪k • P - C • F - f • Y_v, ε • F - f • Y_v⟫ =
        ε * (k * ⟪F, P⟫ - C * ⟪F, F⟫) - f * (k * w - (u - 2 * ε) * x_ - f) * YY := by
      rw [inner_sub_left, inner_sub_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_smul_left, hP_lin, hF_lin, hY_lin]
      dsimp only [C]; ring
    rw [hA_eq, hX_eq, hA_exp]; dsimp only [D0, N0]; field_simp [hYY_ne]
  have hmov_1 : ε * (k * D0 - C * N0) ≤ f * (k * w - (u - 2 * ε) * x_ - f) := by
    rw [hAX_exp] at hmov_raw
    by_contra hc; push Not at hc
    linarith only [hmov_raw, mul_pos (sub_pos.mpr hc) hYY_pos]
  have hmov_proj : k * D_ - C * N_ ≤ (E - x_) * (k * w - C * x_ - f) := by
    have h1 := hmov_1
    rw [hD0_eq, hN0_eq] at h1
    have hmul : ε * (k * D_ - C * N_) ≤ ε * ((E - x_) * (k * w - C * x_ - f)) := by
      have hid : ε * ((E - x_) * (k * w - C * x_ - f)) -
          (f * (k * w - (u - 2 * ε) * x_ - f) - ε * (k * (x_ * w) - C * x_ ^ 2)) = 0 := by
        rw [hf_eq]; dsimp only [C]; ring
      linarith only [h1, hid]
    exact le_of_mul_le_mul_left hmul hε_pos
  -- (12): moving row upper bound on I = ε * (D0 / w) / w
  set j0 := min (1 : ℝ) (k / u)
  set b1 := max (k - u) 0
  have hj0_le1 : j0 ≤ 1 := min_le_left _ _
  have huj0_le_k : u * j0 ≤ k := by
    have : j0 ≤ k / u := min_le_right _ _
    have := mul_le_mul_of_nonneg_left this hu_pos.le
    rwa [mul_div_cancel₀ _ hu_pos.ne'] at this
  have hj_le_j0 : N0 / D0 ≤ j0 := le_min ((div_le_one hD0_pos).mpr hN0_le_D0)
    ((div_le_div_iff₀ hD0_pos hu_pos).mpr (by linarith only [hfar]))
  have hkCj0_eq : k - C * j0 = j0 * (ε + b1) := by
    rcases le_or_gt u k with huk | hku
    · have hj : j0 = 1 := min_eq_left ((one_le_div hu_pos).mpr huk)
      have hb : b1 = k - u := max_eq_left (by linarith only [huk])
      rw [hj, hb]; dsimp only [C]; ring
    · have hj : j0 = k / u := min_eq_right ((div_le_one hu_pos).mpr hku.le)
      have hb : b1 = 0 := max_eq_right (by linarith only [hku])
      rw [hj, hb]; dsimp only [C]; field_simp [hu_pos.ne']; ring
  have hkCj0 : 0 < k - C * j0 := by
    rw [hkCj0_eq]
    have hj0_p : 0 < j0 := lt_min one_pos (div_pos H.hk hu_pos)
    have hb_nn : 0 ≤ b1 := le_max_right _ _
    exact mul_pos hj0_p (by linarith only [hε_pos, hb_nn])
  have hAX : ε * (D0 / w) / w ≤ (max 0 (k - (u - 2 * ε) * (x_ / w))) ^ 2 / (4 * (k - C * (N0 / D0))) := by
    have hkCj : 0 < k - C * (N0 / D0) := by nlinarith only [hkCj0, hC_pos, hj_le_j0]
    have h1 := hmov_1
    have hcomp : 4 * (ε * (k * D0 - C * N0)) ≤ (k * w - (u - 2 * ε) * x_) ^ 2 := by
      have hid : (k * w - (u - 2 * ε) * x_) ^ 2 - 4 * (f * (k * w - (u - 2 * ε) * x_ - f)) =
          (k * w - (u - 2 * ε) * x_ - 2 * f) ^ 2 := by ring
      linarith only [h1, hid, sq_nonneg (k * w - (u - 2 * ε) * x_ - 2 * f)]
    have hRHS : (k * w - (u - 2 * ε) * x_) ^ 2 ≤ (max 0 (k * w - (u - 2 * ε) * x_)) ^ 2 := by
      rcases le_or_gt 0 (k * w - (u - 2 * ε) * x_) with hp | hn
      · rw [max_eq_right hp]
      · have hpos_in : 0 < k * w - (u - 2 * ε) * x_ := by
          have : 0 ≤ k * D0 - C * N0 := by
            have := (div_le_iff₀ hD0_pos).mp hj_le_j0
            nlinarith only [hkCj0, hD0_pos, this, hC_pos]
          have h1' : 0 ≤ f * (k * w - (u - 2 * ε) * x_ - f) := (mul_nonneg hε_pos.le this).trans h1
          have h2' : 0 ≤ k * w - (u - 2 * ε) * x_ - f := nonneg_of_mul_nonneg_right h1' hf_pos
          linarith only [h2', hf_pos]
        linarith only [hn, hpos_in]
    have hfin : 4 * (k - C * (N0 / D0)) * (ε * (D0 / w) / w) ≤
        (max 0 (k - (u - 2 * ε) * (x_ / w))) ^ 2 := by
      have hL : 4 * (k - C * (N0 / D0)) * (ε * (D0 / w) / w) = 4 * (ε * (k * D0 - C * N0)) / w ^ 2 := by
        field_simp [hD0_pos.ne', hw_pos.ne']
      have hRr : (max 0 (k - (u - 2 * ε) * (x_ / w))) ^ 2 = (max 0 (k * w - (u - 2 * ε) * x_)) ^ 2 / w ^ 2 := by
        have hm : w * max 0 (k - (u - 2 * ε) * (x_ / w)) = max 0 (k * w - (u - 2 * ε) * x_) := by
          rw [mul_max_of_nonneg _ _ hw_pos.le, mul_zero]; congr 1; field_simp [hw_pos.ne']
        rw [← hm]; field_simp [hw_pos.ne']
      rw [hL, hRr]; exact div_le_div_of_nonneg_right (hcomp.trans hRHS) (sq_nonneg w)
    rw [le_div_iff₀ (by linarith only [hkCj])]; linarith only [hfin]
  -- (6): scale lower bound from v = w + ν ≤ Hsc / a
  have hscale6 : (1 + ε * (x_ / w)) * (a * ε * (D0 / w) / Hsc) ≤ ε * (D0 / w) / w := by
    have hw_ex_le : w + ε * x_ ≤ Hsc / a := by
      have h1 : w + ε * x_ = v + f := by
        rw [hf_eq]; dsimp only [w, x_, ε, eps_of]; field_simp [hs1_ne]; ring
      have h2 : Hsc / a = b / a + f := by
        dsimp only [Hsc, δ, f, del_of, f_of, g_of]; field_simp [H.ha.ne', h1ck_ne]; ring
      have h3 : v ≤ b / a := (le_div_iff₀ H.ha).mpr (by linarith only [hav_le])
      linarith only [h1, h2, h3]
    have hmul := mul_le_mul_of_nonneg_right hw_ex_le (div_nonneg (mul_nonneg (mul_nonneg H.ha.le hε_pos.le) (div_nonneg hD0_pos.le hw_pos.le)) (mul_pos hH_pos hw_pos).le)
    have hL : (w + ε * x_) * (a * ε * (D0 / w) / (Hsc * w)) = (1 + ε * (x_ / w)) * (a * ε * (D0 / w) / Hsc) := by
      field_simp [hw_pos.ne', hH_pos.ne']
    have hRr : Hsc / a * (a * ε * (D0 / w) / (Hsc * w)) = ε * (D0 / w) / w := by
      field_simp [H.ha.ne', hH_pos.ne', hw_pos.ne']
    linarith only [hmul, hL, hRr]
  -- Step 1: (13) + (17) → (18) → k1_eps_lt_01: ε < 1/10!
  have h13 := k1_eq13 H.ha H.hh hε_pos hR_lb hC_pos (by dsimp only [C]; ring) hk_ge rfl
    hH_pos hHk_pos hHk_ge_H rfl hM_pos hR_eq hΔ_lt1 hT_pos hw_pos hx_lb hζ_le_j hD0_pos hN0_pos
    hDQ hscale6 hj_le_j0 hj0_le1 huj0_le_k hkCj0 hAX
  have hlam17 := k1_lambda_lb H.hh hf_pos hR_lb hε_pos hk_ge hu_pos rfl rfl hΔ_lt1 hΔ_pos rfl hT_pos
    hH_pos hH_lb (by dsimp only [Hk, Hsc]) rfl
  have h18 : 4 * R * (R + ε) * (ε + b1) ≤ (Δ + ε) * (Δ + 2 * ε) ^ 2 := by
    have hΛ_lb : R / (R + ε) ≤ Hk * T * j0 / (Hsc * (u * j0 + n)) := by
      have h1 := hlam17.1.trans hlam17.2
      change R / (R + ε) ≤ (k * (1 - δ + h * f - h * f) + h * f) * (R - (k * R - u)) * min 1 (k / u) /
        (Hsc * (u * min 1 (k / u) + (1 - k))) at h1
      have hHk_eq : k * (1 - δ + h * f - h * f) + h * f = Hk := by dsimp only [Hk]; ring
      rw [hHk_eq] at h1; exact h1
    have hj0_p : 0 < j0 := lt_min one_pos (div_pos H.hk hu_pos)
    have hden_p : 0 < Hsc * (u * j0 + n) := by
      have : 0 < u * j0 + n := by
        rcases le_or_gt u k with huk | hku
        · have hj : j0 = 1 := min_eq_left ((one_le_div hu_pos).mpr huk)
          rw [hj]; dsimp only [n]
          have h1' : k * R - u < 1 := by dsimp only [Δ] at hΔ_lt1; linarith only [hΔ_lt1]
          nlinarith only [h1', hR_lb, hk_ge]
        · have hj : j0 = k / u := min_eq_right ((div_le_one hu_pos).mpr hku.le)
          rw [hj]; dsimp only [n]; field_simp [hu_pos.ne']; norm_num
      exact mul_pos hH_pos this
    have h13' : 4 * (R + ε) ^ 2 * (ε + b1) * (Hk * T * j0 / (Hsc * (u * j0 + n))) ≤
        (Δ + ε) * (Δ + 2 * ε) ^ 2 := by
      rw [mul_div_assoc', div_le_iff₀ hden_p]
      have hM_le : M ≤ Δ + ε := by dsimp only [M, C, Δ]; linarith only
      have h13_sub : 4 * (R + ε) ^ 2 * (j0 * (ε + b1)) * Hk * T ≤
          (Δ + ε) * (Δ + 2 * ε) ^ 2 * Hsc * (u * j0 + n) := by
        rw [hkCj0_eq] at h13
        have : M * (M + ε) ^ 2 * Hsc * (u * j0 + n) ≤ (Δ + ε) * (Δ + 2 * ε) ^ 2 * Hsc * (u * j0 + n) := by
          have : M * (M + ε) ^ 2 = (Δ + ε) * (Δ + 2 * ε) ^ 2 := by dsimp only [M, C, Δ]; ring
          rw [this]
        have hT_eq : u + n * R = T := by dsimp only [T, Δ, n]; ring
        rw [hT_eq] at h13; linarith only [h13, this]
      linarith only [h13_sub]
    have hmul := mul_le_mul_of_nonneg_left hΛ_lb (show 0 ≤ 4 * (R + ε) ^ 2 * (ε + b1) by
      have : 0 ≤ b1 := le_max_right _ _; positivity)
    have hsimp : 4 * (R + ε) ^ 2 * (ε + b1) * (R / (R + ε)) = 4 * R * (R + ε) * (ε + b1) := by
      field_simp [(by linarith only [hR_pos, hε_pos] : R + ε ≠ 0)]
    linarith only [hmul, hsimp, h13']
  have h19 : ε < (k - Δ / R) * (R - 1) := by
    have ht_lt_RE : t < R * E := by
      have : t - E ≤ (R - 1) * x_ := by linarith only [hax_lb, hax_ub]
      have hx_lt_E : x_ < E := by
        have : (s - 1) * ν < 0 := mul_neg_of_pos_of_neg hs1_pos hnu_neg
        dsimp only [x_]; linarith only [this]
      have : (R - 1) * x_ < (R - 1) * E := mul_lt_mul_of_pos_left hx_lt_E (by linarith only [hR_lb])
      linarith only [‹t - E ≤ (R - 1) * x_›, this]
    have htC_gt : u * E < t * C := by
      have h1 : C * (t - E) > f := by
        have : t * (c - k) - (s - 1) * e > 0 := hgn1
        have h2 : C * (t - E) - f = (t * (c - k) - (s - 1) * e) / (s - 1) := by
          dsimp only [C, u, E, f, ε, u_of, E_of, f_of, g_of, eps_of]
          field_simp [hs1_ne, h1ck_ne]; ring
        rw [sub_eq_add_neg]; linarith only [h2, div_pos this hs1_pos]
      rw [hf_eq] at h1; dsimp only [C] at h1 ⊢; linarith only [h1]
    have hCR_gt : u < C * R := by
      have : u * E < (R * E) * C := htC_gt.trans (mul_lt_mul_of_pos_right ht_lt_RE hC_pos)
      exact lt_of_mul_lt_mul_right (by linarith only [this]) hE_pos.le
    have h1 : ε < u / R * (R - 1) := by
      have h2 : C * R - u = u * (R - 1) - ε * R := by dsimp only [C]; ring
      have h3 : ε * R < u * (R - 1) := by linarith only [hCR_gt, h2]
      rw [div_mul_eq_mul_div, lt_div_iff₀ hR_pos]; linarith only [h3]
    have h2 : u / R = k - Δ / R := by dsimp only [Δ]; field_simp [hR_pos.ne']; ring
    rwa [h2] at h1
  have h20_raw : k * (1 - Δ / R) ≤ h + h * f * (Δ / R) := by
    have hFar_sc : k * T ≤ h * R + h * f * Δ := by
      have hid : ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)) * (a - h) -
          ((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k)) =
          g * h * (s - 1) * (h * R + h * f * Δ - k * δ * Δ - k * T) := by
        dsimp only [T, Δ, R, r, u, g, ε, f, δ, R_of, r_of, u_of, g_of, eps_of, f_of, del_of]
        field_simp [H.hh.ne', hs1_ne, h1ck_ne]; ring
      have hnn : 0 ≤ g * h * (s - 1) * (h * R + h * f * Δ - k * δ * Δ - k * T) := by
        linarith only [hid, hFar']
      have h1 : 0 ≤ h * R + h * f * Δ - k * δ * Δ - k * T :=
        nonneg_of_mul_nonneg_right hnn (mul_pos (mul_pos hg_pos H.hh) hs1_pos)
      have h2 : 0 ≤ k * δ * Δ := mul_nonneg (mul_nonneg H.hk.le hδ_pos.le) hΔ_pos.le
      linarith only [h1, h2]
    have hdiv := div_le_div_of_nonneg_right hFar_sc hR_pos.le
    have hL : k * T / R = k * (1 - Δ / R) := by dsimp only [T]; field_simp [hR_pos.ne']
    have hRr : (h * R + h * f * Δ) / R = h + h * f * (Δ / R) := by field_simp [hR_pos.ne']
    linarith only [hdiv, hL, hRr]
  have h20a : k * (1 - Δ / R) ≤ h * (1 + ε / R) := by
    have hfΔ_le : f * Δ ≤ ε := by
      have h1 : 0 < h * (1 + e) - k * (1 - b) :=
        pos_of_mul_pos_right (lt_of_le_of_lt (mul_nonneg (by linarith only [ht]) (by linarith only [hK_gt_h, H.hh])) hOS') H.hs.le
      have h2 : h * (1 + e) - k * (1 - b) = h * (1 - Δ * E - k * τ) := by
        dsimp only [Δ, R, r, u, g, ε, E, τ, δ, R_of, r_of, u_of, g_of, eps_of, E_of, tau_of, del_of]
        field_simp [H.hh.ne', hs1_ne, h1ck_ne]; ring
      have h3 : 0 < 1 - Δ * E - k * τ := pos_of_mul_pos_right (by linarith only [h1, h2]) H.hh.le
      have hΔE : Δ * E < 1 := by linarith only [h3, mul_pos H.hk hτ_pos]
      rw [hf_eq]; nlinarith only [hΔE, hε_pos]
    have h1 : h * f * (Δ / R) ≤ h * (ε / R) := by
      have h2 : f * (Δ / R) ≤ ε / R := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hfΔ_le hR_pos.le
      nlinarith only [h2, H.hh]
    linarith only [h20_raw, h1]
  have h20b : k * (1 - Δ / R) ≤ h + (ε / R) * (Δ / R) := by
    have hhf_le : h * f ≤ ε / R := by
      have h1 : 1 - δ - h * R * E = b := by
        dsimp only [δ, R, r, E, ε, u, del_of, R_of, r_of, E_of, u_of, g_of, eps_of]
        field_simp [H.hh.ne', hs1_ne, h1ck_ne]; ring
      have h2 : h * R * E < 1 := by linarith only [H.hb, hδ_pos, h1]
      rw [hf_eq, le_div_iff₀ hR_pos]
      have : h * (ε * E) * R = ε * (h * R * E) := by ring
      rw [this]; nlinarith only [h2, hε_pos]
    have h1 : h * f * (Δ / R) ≤ (ε / R) * (Δ / R) :=
      mul_le_mul_of_nonneg_right hhf_le (div_nonneg hΔ_pos.le hR_pos.le)
    linarith only [h20_raw, h1]
  have h21 : h < k * (ε / R) / (k - 1 + (2 * k - 1) * (ε / R)) := by
    have hden : 0 < k - 1 + (2 * k - 1) * (ε / R) := by
      have : 0 < ε / R := div_pos hε_pos hR_pos
      nlinarith only [hk_ge, this]
    rw [lt_div_iff₀ hden]
    have ha_eq : a * (ε / R) = h * (1 + ε / R) := by
      have h1 : a * ε = h * (R + ε) := hR_eq
      have h2 : a * ε / R = h * (R + ε) / R := congrArg (· / R) h1
      field_simp [hR_pos.ne'] at h2 ⊢; linarith only [h2]
    have hAK_mul := mul_lt_mul_of_pos_right hAK' (div_pos hε_pos hR_pos)
    rw [show a * (k - 1) * (ε / R) = (a * (ε / R)) * (k - 1) by ring, ha_eq] at hAK_mul
    linarith only [hAK_mul]
  have hε_lt01 : ε < (1 : ℝ) / 10 :=
    k1_eps_lt_01 H.hh hf_pos hR_lb hε_pos hk_ge hu_pos rfl hΔ_pos hΔ_lt1 rfl hT_pos rfl
      h19 h20a h20b h21 h18
  -- Step 2: (8) + (14) + (27) + (28) → k1_bootstrap → (30)!
  have hscale8 : ∀ {p : ℝ}, p = D0 / w →
      ε * (R * (N0 / D0) - 1) * p ≥ S * τ * p + w * (R * (x_ / w) - 1) * (1 + ε * (x_ / w)) := by
    intro p hp
    have hRstar_eq : Rstar_of a b h c e k s = R + S * τ := by
      unfold Rstar_of
      change (R * (1 + f) + ε * τ) / (1 + f - τ) = R + (R + ε) / (1 + f - τ) * τ
      have hd : 1 + f - τ ≠ 0 := by linarith only [hτ_lt]
      field_simp [hd]; ring
    have hQR' : (R + S * τ) * D0 ≤ L0 := by
      have hdiv := div_le_div_of_nonneg_right hQR hYY_pos.le
      rw [hRstar_eq] at hdiv
      have hL : (R + S * τ) * ⟪F, P⟫ / YY = (R + S * τ) * D0 := by dsimp only [D0]; ring
      rwa [hL] at hdiv
    have hZV_raw' : L0 - R * D0 + σ * (w + ε * x_) ≤ ε * (R * N0 - D0) := by
      rw [hL0_eq, hD0_eq, hN0_eq]
      have h3 : w ^ 2 - R * (x_ * w) + ε * (x_ * w - R * x_ ^ 2) + σ * (w + ε * x_) = 0 := by
        dsimp only [σ]; ring
      linarith only [hL_ub, h3]
    have hcomb : S * τ * D0 + σ * (w + ε * x_) ≤ ε * (R * N0 - D0) := by linarith only [hQR', hZV_raw']
    have hdiv := div_le_div_of_nonneg_right hcomb hw_pos.le
    rw [hp]
    have hL : (S * τ * D0 + σ * (w + ε * x_)) / w = S * τ * (D0 / w) + w * (R * (x_ / w) - 1) * (1 + ε * (x_ / w)) := by
      dsimp only [σ]; field_simp [hw_pos.ne']
    have hRr : ε * (R * N0 - D0) / w = ε * (R * (N0 / D0) - 1) * (D0 / w) := by
      field_simp [hw_pos.ne', hD0_pos.ne']
    linarith only [hdiv, hL, hRr]
  have hτ_ub : τ ≤ ε * (R - 1) * (1 + f) / (R * lam1) := by
    have h1 := hscale8 rfl
    have hη_nn : 0 ≤ R * (x_ / w) - 1 := by
      have : 1 ≤ R * (x_ / w) := by
        have h1' : w ≤ R * x_ := hax_ub
        rw [mul_div_assoc', one_le_div hw_pos]; exact h1'
      linarith only [this]
    have h2 : S * τ * (D0 / w) ≤ ε * (R * (N0 / D0) - 1) * (D0 / w) := by
      have : 0 ≤ w * (R * (x_ / w) - 1) * (1 + ε * (x_ / w)) :=
        mul_nonneg (mul_nonneg hw_pos.le hη_nn) (by positivity)
      linarith only [h1, this]
    have h3 : S * τ ≤ ε * (R * (N0 / D0) - 1) :=
      le_of_mul_le_mul_right h2 (div_pos hD0_pos hw_pos)
    have h4 : S * τ ≤ ε * (R - 1) := h3.trans (by
      have hND : N0 / D0 ≤ 1 := (div_le_one hD0_pos).mpr hN0_le_D0
      have hRN : R * (N0 / D0) - 1 ≤ R - 1 := by nlinarith only [hND, hR_pos]
      exact mul_le_mul_of_nonneg_left hRN hε_pos.le)
    dsimp only [S] at h4
    have hden_p : 0 < 1 + f - τ := by linarith only [hτ_lt]
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_p] at h4
    rw [le_div_iff₀ (mul_pos hR_pos (by dsimp only [lam1]; linarith only [hε_pos]))]
    dsimp only [lam1]; linarith only [h4]
  have hδ_lt_ε : δ < ε := by
    have hhf_le : h * f ≤ ε / R := by
      have h1 : 1 - δ - h * R * E = b := by
        dsimp only [δ, R, r, E, ε, u, del_of, R_of, r_of, E_of, u_of, g_of, eps_of]
        field_simp [H.hh.ne', hs1_ne, h1ck_ne]; ring
      have h2 : h * R * E < 1 := by linarith only [H.hb, hδ_pos, h1]
      rw [hf_eq, le_div_iff₀ hR_pos]
      have : h * (ε * E) * R = ε * (h * R * E) := by ring
      rw [this]; nlinarith only [h2, hε_pos]
    have hδ_eq : δ = h * τ := by dsimp only [τ, tau_of, δ, del_of]; field_simp [H.hh.ne']
    have hlam_p : 0 < R * lam1 := mul_pos hR_pos (by dsimp only [lam1]; linarith only [hε_pos])
    have h1 : δ * (R * lam1) ≤ ε * (R - 1) * (h + h * f) := by
      rw [hδ_eq]
      have hmul := mul_le_mul_of_nonneg_left hτ_ub H.hh.le
      have hmul2 := mul_le_mul_of_nonneg_right hmul hlam_p.le
      have hRr : h * (ε * (R - 1) * (1 + f) / (R * lam1)) * (R * lam1) = ε * (R - 1) * (h + h * f) := by
        rw [mul_assoc, mul_comm (ε * (R - 1) * (1 + f) / (R * lam1)) (R * lam1), mul_div_cancel₀ _ hlam_p.ne']; ring
      linarith only [hmul2, hRr]
    have h2 : h + h * f < lam1 := by
      have : ε / R < ε := (div_lt_iff₀ hR_pos).mpr (by nlinarith only [hR_lb, hε_pos])
      dsimp only [lam1]; linarith only [hh1, hhf_le, this]
    have h3 : ε * (R - 1) * (h + h * f) < ε * (R * lam1) := by
      have hL : ε * (R - 1) * (h + h * f) < ε * (R - 1) * lam1 :=
        mul_lt_mul_of_pos_left h2 (mul_pos hε_pos (by linarith only [hR_lb]))
      have hRr : ε * (R - 1) * lam1 < ε * (R * lam1) := by
        have hlam1_p : 0 < lam1 := by dsimp only [lam1]; linarith only [hε_pos]
        nlinarith only [hε_pos, hlam1_p]
      linarith only [hL, hRr]
    exact lt_of_mul_lt_mul_right (by linarith only [h1, h3]) hlam_p.le
  have h27 : (1 - ε) / (1 + ε) < a * ε := by
    have hj0_p : 0 < j0 := lt_min one_pos (div_pos H.hk hu_pos)
    have huj0n_p : 0 < u * j0 + n := by
      rcases le_or_gt u k with huk | hku
      · have hj : j0 = 1 := min_eq_left ((one_le_div hu_pos).mpr huk)
        rw [hj]; dsimp only [n]
        have h1' : k * R - u < 1 := by dsimp only [Δ] at hΔ_lt1; linarith only [hΔ_lt1]
        nlinarith only [h1', hR_lb, hk_ge]
      · have hj : j0 = k / u := min_eq_right ((div_le_one hu_pos).mpr hku.le)
        rw [hj]; dsimp only [n]; field_simp [hu_pos.ne']; norm_num
    have hf_lt_ε : f < ε := by
      have hE_lt1 : E < 1 := by linarith only [hJ_pos, ht]
      rw [hf_eq]; nlinarith only [hE_lt1, hε_pos]
    have hM_le : M ≤ lam1 := by dsimp only [M, C, Δ, lam1]; linarith only [hΔ_lt1]
    have hp0_lt1 : p0 < 1 := by
      dsimp only [p0, lam1]
      rw [div_lt_one (by linarith only [hε_pos])]
      linarith only [hf_lt_ε, hJ_pos]
    have hDQ_p0 : Hk * T * j0 ≤ h * M * (u * j0 + n) * p0 * R := by
      have h1 : u * N0 + n * D0 ≤ (u * j0 + n) * p0 * w / j0 := by
        have hN0_le_j0D0 : N0 ≤ j0 * D0 := (div_le_iff₀ hD0_pos).mp hj_le_j0
        have hn_np : n ≤ 0 := by dsimp only [n]; linarith only [hk_ge]
        have h_j0 : j0 * (u * N0 + n * D0) ≤ (u * j0 + n) * N0 := by
          nlinarith only [hN0_le_j0D0, hn_np]
        have h_w : (u * j0 + n) * N0 ≤ (u * j0 + n) * (p0 * w) :=
          mul_le_mul_of_nonneg_left hN0_le huj0n_p.le
        rw [le_div_iff₀ hj0_p]; linarith only [h_j0, h_w]
      have h2 : Hk * (u * (w / R) + n * w) ≤ Hk * (u * x_ + n * w) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hx_lb, hu_pos]) hHk_pos.le
      have h3 : u * (w / R) + n * w = T * w / R := by dsimp only [T, Δ, n]; field_simp [hR_pos.ne']; ring
      have h4 : h * M * (u * N0 + n * D0) ≤ h * M * ((u * j0 + n) * p0 * w / j0) :=
        mul_le_mul_of_nonneg_left h1 (mul_pos H.hh hM_pos).le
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
      have h1 := hlam17.2
      have hHk_eq : k * (1 - δ + h * f - h * f) + h * f = Hk := by dsimp only [Hk]; ring
      change (k * (1 - δ + h * f - h * f) + h * f) / (k * Hsc) ≤
        (k * (1 - δ + h * f - h * f) + h * f) * (R - (k * R - u)) * min 1 (k / u) /
          (Hsc * (u * min 1 (k / u) + (1 - k))) at h1
      rw [hHk_eq] at h1
      rw [div_le_div_iff₀ (mul_pos H.hk hH_pos) (mul_pos hH_pos huj0n_p)] at h1
      exact le_of_mul_le_mul_left (by dsimp only [T, n, j0]; linarith only [h1]) hH_pos
    have h1δ_le : 1 - δ ≤ h * M * p0 * R := by
      have h1 : Hk * (u * j0 + n) ≤ k * (h * M * (u * j0 + n) * p0 * R) := by
        have hmul := mul_le_mul_of_nonneg_left hDQ_p0 H.hk.le
        linarith only [hlam17_1, hmul]
      have h2 : Hk ≤ k * (h * M * p0 * R) :=
        le_of_mul_le_mul_right (by linarith only [h1]) huj0n_p
      have h3 : k * (1 - δ) ≤ Hk := by dsimp only [Hk]; linarith only [mul_pos H.hh hf_pos]
      exact le_of_mul_le_mul_left (by linarith only [h3, h2]) H.hk
    have h_ae_lb : (1 - δ) * (R + ε) ≤ a * ε * M * p0 * R := by
      rw [hR_eq]
      have := mul_le_mul_of_nonneg_right h1δ_le (by linarith only [hR_pos, hε_pos] : 0 ≤ R + ε)
      linarith only [this]
    have hMp0 : M * p0 < 1 + ε := by
      calc M * p0 < M * 1 := mul_lt_mul_of_pos_left hp0_lt1 hM_pos
        _ = M := mul_one M
        _ ≤ lam1 := hM_le
        _ = 1 + ε := rfl
    have hnum : (1 - ε) * R < (1 - δ) * (R + ε) := by
      have h1 : (1 - ε) * R < (1 - δ) * R := mul_lt_mul_of_pos_right (by linarith only [hδ_lt_ε]) hR_pos
      have h2 : 0 < (1 - δ) * ε := mul_pos (by
        dsimp only [δ, del_of, g_of]
        have : 0 < (a - h) * e / (1 + c - k) := div_pos (mul_pos (by linarith only [hha]) H.he) hg_pos
        linarith only [H.hb, this]) hε_pos
      linarith only [h1, h2]
    rw [div_lt_iff₀ (by linarith only [hε_pos])]
    have hfin : (1 - ε) * R < a * ε * (1 + ε) * R := by
      have h1 : a * ε * M * p0 * R < a * ε * (1 + ε) * R := by
        have haε_p : 0 < a * ε := mul_pos H.ha hε_pos
        calc a * ε * M * p0 * R = (a * ε * R) * (M * p0) := by ring
          _ < (a * ε * R) * (1 + ε) := mul_lt_mul_of_pos_left hMp0 (mul_pos haε_p hR_pos)
          _ = a * ε * (1 + ε) * R := by ring
      linarith only [hnum, h_ae_lb, h1]
    exact lt_of_mul_lt_mul_right hfin hR_pos.le
  -- Step 2: (14) + (17) → (28) → (29) → k1_bootstrap → (30) → k1_needle_close
  have hj0_p : 0 < j0 := lt_min one_pos (div_pos H.hk hu_pos)
  have huj0n_p : 0 < u * j0 + n := by
    rcases le_or_gt u k with huk | hku
    · have hj : j0 = 1 := min_eq_left ((one_le_div hu_pos).mpr huk)
      rw [hj]; dsimp only [n]
      have h1' : k * R - u < 1 := by dsimp only [Δ] at hΔ_lt1; linarith only [hΔ_lt1]
      nlinarith only [h1', hR_lb, hk_ge]
    · have hj : j0 = k / u := min_eq_right ((div_le_one hu_pos).mpr hku.le)
      rw [hj]; dsimp only [n]; field_simp [hu_pos.ne']; norm_num
  have hΛ_ge : 1 - (k - 1) * ε / k ≤ Hk * T * j0 / (Hsc * (u * j0 + n)) := by
    have h1 : Hk / (k * Hsc) ≤ Hk * T * j0 / (Hsc * (u * j0 + n)) := by
      have hlt := hlam17.2
      have hHk_eq : k * (1 - δ + h * f - h * f) + h * f = Hk := by dsimp only [Hk]; ring
      change (k * (1 - δ + h * f - h * f) + h * f) / (k * Hsc) ≤
        (k * (1 - δ + h * f - h * f) + h * f) * (R - (k * R - u)) * min 1 (k / u) /
          (Hsc * (u * min 1 (k / u) + (1 - k))) at hlt
      rwa [hHk_eq] at hlt
    have h2 : 1 - (k - 1) * ε / k ≤ Hk / (k * Hsc) := by
      have hhf_le_eps : h * f / Hsc ≤ ε := by
        have h6' : h * R * f / ε ≤ Hsc := by linarith only [hH_lb, mul_pos H.hh hf_pos]
        have h7' : h * R * f ≤ Hsc * ε := (div_le_iff₀ hε_pos).mp h6'
        rw [div_le_iff₀ hH_pos]; nlinarith only [h7', hR_lb, mul_pos H.hh hf_pos]
      have hid : Hk / (k * Hsc) = 1 - (k - 1) * (h * f / Hsc) / k := by
        have hHk_eq : Hk = k * (Hsc - h * f) + h * f := by dsimp only [Hk, Hsc]; ring
        rw [hHk_eq]; field_simp [H.hk.ne', hH_pos.ne']; ring
      rw [hid]
      have h3' : (k - 1) * (h * f / Hsc) / k ≤ (k - 1) * ε / k :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhf_le_eps (by linarith only [hk_ge])) H.hk.le
      linarith only [h3']
    exact h2.trans h1
  have h14_raw : 4 * R * (R + ε) ^ 2 * (ε + b1) * (1 - (t - E) / (1 + f)) *
      (Hk * T * j0 / (Hsc * (u * j0 + n))) ≤ lam1 * (Δ + ε) * (Δ + 2 * ε) ^ 2 := by
    have hlam1_p : 0 < lam1 := by dsimp only [lam1]; linarith only [hε_pos]
    have h1fτ_p : 0 < 1 + f - τ := by linarith only [hτ_lt]
    have hSp0 : S * p0 = (R + ε) * ((1 + f - (t - E)) / (lam1 * (1 + f - τ))) := by
      have hlam_eq : lam1 = 1 + ε := rfl
      rw [hlam_eq]; dsimp only [S, p0]
      field_simp [(by linarith only [hε_pos] : 1 + ε ≠ 0), h1fτ_p.ne']
    have hSp_gt1 : 1 + ε / R ≤ S * p0 := by
      rw [hSp0]
      have h1' : (R + ε) * (1 - (t - E) / (1 + f)) / lam1 ≤ (R + ε) * ((1 + f - (t - E)) / (lam1 * (1 + f - τ))) := by
        have h1f_p : 0 < 1 + f := by linarith only [hf_pos]
        have hfrac : (1 + f - (t - E)) / (1 + f) ≤ (1 + f - (t - E)) / (1 + f - τ) := by
          apply div_le_div_of_nonneg_left _ h1fτ_p (by linarith only [hτ_pos])
          have hE_lt1 : E < 1 := by linarith only [hJ_pos, ht]
          linarith only [ht, hf_pos, hE_pos]
        calc (R + ε) * (1 - (t - E) / (1 + f)) / lam1
            = (R + ε) * ((1 + f - (t - E)) / (1 + f)) / lam1 := by
                have : 1 - (t - E) / (1 + f) = (1 + f - (t - E)) / (1 + f) := by field_simp [h1f_p.ne']
                rw [this]
          _ ≤ (R + ε) * ((1 + f - (t - E)) / (1 + f - τ)) / lam1 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac (by linarith only [hR_pos, hε_pos])) hlam1_p.le
          _ = (R + ε) * ((1 + f - (t - E)) / (lam1 * (1 + f - τ))) := by
              rw [mul_div_assoc, div_div, mul_comm (1 + f - τ) lam1]
      have h2' : 1 + ε / R ≤ (R + ε) * (1 - (t - E) / (1 + f)) / lam1 := by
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
          nlinarith only [h1''.trans h27, hε_lt01, H.ha]
        have hk1' : k < (114 : ℝ) / 100 := by
          have h1'' : a * (k - 1) < k := hAK'.trans_le (by nlinarith only [H.hh, H.hk])
          nlinarith only [h1'', ha1', hk_ge]
        have hε_gt029 : (292 : ℝ) / 10000 < ε := by
          have h1'' : (9 : ℝ) / 11 < (1 - ε) / (1 + ε) := by
            rw [div_lt_div_iff₀ (by norm_num) hlam1_p]; linarith only [hε_lt01]
          nlinarith only [h1''.trans h27, ha_lt28, hε_pos]
        have hΔ_gt038 : (38 : ℝ) / 100 < Δ := by
          by_contra hc; push Not at hc
          have h18' : 4 * ε < (Δ + ε) * (Δ + 2 * ε) ^ 2 := by
            have hb_nn : 0 ≤ b1 := le_max_right _ _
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
        have hdiff : (R + ε) * (1 - (1 - 1 / R) / a) - (1 + ε / R) * lam1 =
            (R - 1) * (1 - (R + ε) / (a * R)) - ε * (1 + ε) / R := by
          have hlam_eq : lam1 = 1 + ε := rfl
          rw [hlam_eq]; field_simp [hR_pos.ne', H.ha.ne']; ring
        have hfac_lb : (865 : ℝ) / 1000 < 1 - (R + ε) / (a * R) := by
          have : (R + ε) / (a * R) < (135 : ℝ) / 1000 := by
            rw [div_lt_iff₀ (mul_pos H.ha hR_pos)]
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
    have hm_pos : 0 < R * (N0 / D0) - 1 := by
      have : R * (N0 / D0) - 1 = (R * N0 - D0) / D0 := by field_simp [hD0_pos.ne']
      rw [this]; exact div_pos hRN0_D0_pos hD0_pos
    have hscale7 : S * (D0 / w) * (a * ε * (D0 / w) / Hsc) -
        ((R * (x_ / w) - 1) / (R * (N0 / D0) - 1)) * (S * (D0 / w) - 1 - ε / R) ≤ ε * (D0 / w) / w := by
      -- From hperp_raw: a * ε * (R * N0 - D0) ≤ Hsc * (σ + τ)
      have hperp_sc : a * ε * (R * N0 - D0) ≤ Hsc * (σ + τ) := by
        have hz_eq : ⟪x 0 - x 1, Y_v⟫ / YY = z_val := by
          rw [hO_eq, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
              real_inner_smul_left, hPY, hFY, show ⟪Y_v, Y_v⟫ = YY from rfl]
          dsimp only [z_val, σ, R, r, R_of, r_of]; field_simp [hYY_ne, H.hh.ne']; ring
        have hF_lin : ∀ α β γ : ℝ, ⟪F, α • P + β • F + γ • Y_v⟫ = α * ⟪F, P⟫ + β * ⟪F, F⟫ + γ * x_ * YY := by
          intro α β γ
          rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
              real_inner_smul_right, hFY]; ring
        have hY_lin : ∀ α β γ : ℝ, ⟪Y_v, α • P + β • F + γ • Y_v⟫ = (α * w + β * x_ + γ) * YY := by
          intro α β γ
          have hYF : ⟪Y_v, F⟫ = x_ * YY := by rw [real_inner_comm]; exact hFY
          rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
              real_inner_smul_right, hYP, hYF, show ⟪Y_v, Y_v⟫ = YY from rfl]; ring
        have hXV_eq : -⟪X, (1 / h) • ((x 0 - x 1) - (⟪x 0 - x 1, Y_v⟫ / YY) • Y_v)⟫ =
            ε * (R * N0 - D0 - σ * x_) * YY := by
          rw [hV_eq, show P - R • F + σ • Y_v = (1 : ℝ) • P + (-R) • F + σ • Y_v by module,
              hX_eq, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hF_lin, hY_lin]
          dsimp only [D0, N0, σ]; field_simp [hYY_ne]; ring
        have h1z_eq : 1 - z_val = h * (σ + τ) := by
          dsimp only [z_val, τ, tau_of]; field_simp [H.hh.ne']; ring
        have hbav_eq : b - a * ν = Hsc - a * ε * x_ := by
          dsimp only [Hsc, δ, f, x_, ε, E, del_of, f_of, g_of, eps_of, E_of, u_of]
          field_simp [hs1_ne, h1ck_ne]; ring
        have hp_rw := hperp_raw
        rw [hXV_eq, hz_eq, hXY, h1z_eq] at hp_rw
        have hdiv := div_le_div_of_nonneg_right hp_rw (mul_pos H.hh hYY_pos).le
        have hL : a * h * (ε * (R * N0 - D0 - σ * x_) * YY) / (h * YY) = a * ε * (R * N0 - D0 - σ * x_) := by
          field_simp [H.hh.ne', hYY_ne]
        have hRr : h * (σ + τ) * (b * YY - a * (ν * YY)) / (h * YY) = (σ + τ) * (b - a * ν) := by
          field_simp [H.hh.ne', hYY_ne]
        rw [hL, hRr, hbav_eq] at hdiv
        have hnn : 0 ≤ a * ε * x_ * τ :=
          mul_nonneg (mul_nonneg (mul_nonneg H.ha.le hε_pos.le) hx_pos.le) hτ_pos.le
        linarith only [hdiv, hnn]
      have hτ_lb : (a * ε * (D0 / w) / Hsc) * (R * (N0 / D0) - 1) - (R * (x_ / w) - 1) ≤ τ / w := by
        have hdiv := div_le_div_of_nonneg_right hperp_sc (mul_pos hH_pos hw_pos).le
        have hL : a * ε * (R * N0 - D0) / (Hsc * w) =
            (a * ε * (D0 / w) / Hsc) * (R * (N0 / D0) - 1) := by
          field_simp [hH_pos.ne', hw_pos.ne', hD0_pos.ne']
        have hRr : Hsc * (σ + τ) / (Hsc * w) = (R * (x_ / w) - 1) + τ / w := by
          dsimp only [σ]; field_simp [hH_pos.ne', hw_pos.ne']
        linarith only [hdiv, hL, hRr]
      have h8 := hscale8 rfl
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
        field_simp [hm_pos.ne']
      have hRr : (R * (N0 / D0) - 1) * (ε * (D0 / w) / w) / (R * (N0 / D0) - 1) = ε * (D0 / w) / w := by
        field_simp [hm_pos.ne']
      have hfrac_nn : 0 ≤ (R * (x_ / w) - 1) / (R * (N0 / D0) - 1) := div_nonneg hη_nn hm_pos.le
      linarith only [hdiv_m, hL, hRr, mul_le_mul_of_nonneg_left hmono hfrac_nn]
    have h16 : ε * (j0 - 1 / R) < (3 : ℝ) / 4 := by
      have : j0 - 1 / R < 1 := by linarith only [hj0_le1, div_pos one_pos hR_pos]
      nlinarith only [this, hε_lt01, hε_pos]
    have h14 := k1_eq14 H.ha H.hh hε_pos hR_lb hC_pos (by dsimp only [C]; ring) hk_ge rfl
      hH_pos hHk_pos hHk_ge_H rfl hM_pos hR_eq hS_pos hp0_pos hSp_gt1 hF_Y_raw
      hΔ_lt1 hT_pos hw_pos hx_lb hζ_le_j hD0_pos hN0_pos hm_pos
      hDQ hscale7 hj_le_j0 hj0_le1 huj0_le_k hkCj0 h16 hAX
    rw [hkCj0_eq] at h14
    have hT_eq : u + n * R = T := by dsimp only [T, Δ, n]; ring
    rw [hT_eq] at h14
    have hM_eq : M * (M + ε) ^ 2 = (Δ + ε) * (Δ + 2 * ε) ^ 2 := by dsimp only [M, C, Δ]; ring
    rw [hM_eq] at h14
    have hden_p : 0 < Hsc * (u * j0 + n) := mul_pos hH_pos huj0n_p
    have hlam1_p : 0 < lam1 := by dsimp only [lam1]; linarith only [hε_pos]
    have hSp0 : S * p0 = (R + ε) * ((1 + f - (t - E)) / (lam1 * (1 + f - τ))) := by
      have hlam_eq : lam1 = 1 + ε := rfl
      rw [hlam_eq]; dsimp only [S, p0]
      field_simp [(by linarith only [hε_pos] : 1 + ε ≠ 0), (by linarith only [hτ_lt] : 1 + f - τ ≠ 0)]
    have hSp0_lb : (R + ε) * (1 - (t - E) / (1 + f)) / lam1 ≤ S * p0 := by
      rw [hSp0]
      have h1f_p : 0 < 1 + f := by linarith only [hf_pos]
      have hfrac : (1 + f - (t - E)) / (1 + f) ≤ (1 + f - (t - E)) / (1 + f - τ) := by
        apply div_le_div_of_nonneg_left _ (by linarith only [hτ_lt]) (by linarith only [hτ_pos])
        have hE_lt1 : E < 1 := by linarith only [hJ_pos, ht]
        linarith only [ht, hf_pos, hE_pos]
      calc (R + ε) * (1 - (t - E) / (1 + f)) / lam1
          = (R + ε) * ((1 + f - (t - E)) / (1 + f)) / lam1 := by
              have : 1 - (t - E) / (1 + f) = (1 + f - (t - E)) / (1 + f) := by field_simp [h1f_p.ne']
              rw [this]
        _ ≤ (R + ε) * ((1 + f - (t - E)) / (1 + f - τ)) / lam1 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac (by linarith only [hR_pos, hε_pos])) hlam1_p.le
        _ = (R + ε) * ((1 + f - (t - E)) / (lam1 * (1 + f - τ))) := by
            rw [mul_div_assoc, div_div, mul_comm (1 + f - τ) lam1]
    rw [mul_div_assoc', div_le_iff₀ hden_p]
    have hL : 4 * R * (R + ε) ^ 2 * (ε + b1) * (1 - (t - E) / (1 + f)) * (Hk * T * j0) ≤
        lam1 * (4 * R * (R + ε) * (S * p0) * (j0 * (ε + b1)) * Hk * T) := by
      have hSp_mul : (R + ε) * (1 - (t - E) / (1 + f)) ≤ lam1 * (S * p0) := by
        have h := mul_le_mul_of_nonneg_left hSp0_lb hlam1_p.le
        rwa [mul_div_cancel₀ _ hlam1_p.ne'] at h
      have hc_nn : 0 ≤ 4 * R * (R + ε) * (j0 * (ε + b1)) * Hk * T :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hR_pos]) (by linarith only [hR_pos, hε_pos]))
          (mul_nonneg hj0_p.le (by linarith only [hε_pos, show 0 ≤ b1 from le_max_right _ _]))) hHk_pos.le) hT_pos.le
      have hmul := mul_le_mul_of_nonneg_right hSp_mul hc_nn
      calc 4 * R * (R + ε) ^ 2 * (ε + b1) * (1 - (t - E) / (1 + f)) * (Hk * T * j0)
          = (R + ε) * (1 - (t - E) / (1 + f)) * (4 * R * (R + ε) * (j0 * (ε + b1)) * Hk * T) := by ring
        _ ≤ lam1 * (S * p0) * (4 * R * (R + ε) * (j0 * (ε + b1)) * Hk * T) := hmul
        _ = lam1 * (4 * R * (R + ε) * (S * p0) * (j0 * (ε + b1)) * Hk * T) := by ring
    exact hL.trans (by
      have := mul_le_mul_of_nonneg_left h14 hlam1_p.le
      linarith only [this])
  have hJ_le_1a : (t - E) / (1 + f) ≤ 1 / a := by
    have hJ_le : t - E ≤ w := by linarith only [hax_lb, hx_pos]
    calc (t - E) / (1 + f) ≤ w / 1 := div_le_div₀ hw_pos.le hJ_le one_pos (by linarith only [hf_pos])
      _ = w := div_one w
      _ ≤ 1 / a := hw_ub
  have hR_ge_db : 1 + (Δ - b1) / k ≤ R := by
    have hb1_ge : k - u ≤ b1 := le_max_left _ _
    have h1 : Δ - b1 ≤ k * (R - 1) := by dsimp only [Δ]; linarith only [hb1_ge]
    have h2 : (Δ - b1) / k ≤ R - 1 := (div_le_iff₀ H.hk).mpr (by linarith only [h1])
    linarith only [h2]
  have hb1_nn : 0 ≤ b1 := le_max_right _ _
  have hb1_le_Δ : b1 ≤ Δ := max_le (by dsimp only [Δ]; nlinarith only [H.hk, hR_lb]) hΔ_pos.le
  have h28_raw : ∀ cA cL : ℝ, 0 < cA → cA ≤ 1 - (t - E) / (1 + f) →
      0 < cL → cL ≤ 1 - (k - 1) * ε / k →
        4 * R * (R + ε) ^ 2 * (ε + b1) * cA * cL ≤ (1 + ε) * (Δ + ε) * (Δ + 2 * ε) ^ 2 := by
    intro cA cL hcA hcA_le hcL hcL_le
    have h1a_nn : 0 ≤ 1 - (t - E) / (1 + f) := lt_of_lt_of_le hcA hcA_le |>.le
    have hprod_le : cA * cL ≤ (1 - (t - E) / (1 + f)) * (Hk * T * j0 / (Hsc * (u * j0 + n))) :=
      mul_le_mul hcA_le (hcL_le.trans hΛ_ge) hcL.le h1a_nn
    have hc_nn : 0 ≤ 4 * R * (R + ε) ^ 2 * (ε + b1) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hprod_le hc_nn
    change 4 * R * (R + ε) ^ 2 * (ε + b1) * (1 - (t - E) / (1 + f)) *
      (Hk * T * j0 / (Hsc * (u * j0 + n))) ≤ (1 + ε) * (Δ + ε) * (Δ + 2 * ε) ^ 2 at h14_raw
    linarith only [hmul, h14_raw]
  have hJ_R_b : t - E ≤ (1 - 1 / R) * (1 / a) := by
    have hJ' : t - E ≤ (1 - 1 / R) * w := by
      have : w - w / R = (1 - 1 / R) * w := by ring
      linarith only [hax_lb, hx_lb, this]
    have h1R_nn : 0 ≤ 1 - 1 / R := by have : 1 / R < 1 := (div_lt_one hR_pos).mpr hR_lb; linarith only [this]
    exact hJ'.trans (mul_le_mul_of_nonneg_left hw_ub h1R_nn)
  have hf_le_ε_b : f ≤ ε := by
    have hE_lt1 : E < 1 := by linarith only [hJ_pos, ht]
    rw [hf_eq]; nlinarith only [hE_lt1, hε_pos]
  have hδ_le_b : δ ≤ h * ε * (1 - 1 / R) := by
    have hδ_eq : δ = h * τ := by dsimp only [τ, tau_of, δ, del_of]; field_simp [H.hh.ne']
    have hlam1_p : 0 < lam1 := by dsimp only [lam1]; linarith only [hε_pos]
    have hlam_p : 0 < R * lam1 := mul_pos hR_pos hlam1_p
    have h1 : δ * (R * lam1) ≤ ε * (R - 1) * (h + h * f) := by
      rw [hδ_eq]
      have hmul := mul_le_mul_of_nonneg_left hτ_ub H.hh.le
      have hmul2 := mul_le_mul_of_nonneg_right hmul hlam_p.le
      have hRr : h * (ε * (R - 1) * (1 + f) / (R * lam1)) * (R * lam1) = ε * (R - 1) * (h + h * f) := by
        rw [mul_assoc, mul_comm (ε * (R - 1) * (1 + f) / (R * lam1)) (R * lam1), mul_div_cancel₀ _ hlam_p.ne']; ring
      linarith only [hmul2, hRr]
    have h3 : δ * (R * lam1) ≤ ε * (R - 1) * (h * lam1) :=
      h1.trans (mul_le_mul_of_nonneg_left (by dsimp only [lam1]; nlinarith only [hf_le_ε_b, H.hh])
        (mul_pos hε_pos (by linarith only [hR_lb])).le)
    have hδR : δ * R ≤ h * ε * (R - 1) :=
      le_of_mul_le_mul_left (calc
        lam1 * (δ * R) = δ * (R * lam1) := by ring
        _ ≤ ε * (R - 1) * (h * lam1) := h3
        _ = lam1 * (h * ε * (R - 1)) := by ring) hlam1_p
    have hdiv := (le_div_iff₀ hR_pos).mpr hδR
    rwa [show h * ε * (R - 1) / R = h * ε * (1 - 1 / R) by field_simp [hR_pos.ne']] at hdiv
  have h1δ_ae_b : (1 - δ) * (R + ε) ≤ a * ε * (1 + f) * R := by
    have hM_le : M ≤ lam1 := by dsimp only [M, C, Δ, lam1]; linarith only [hΔ_lt1]
    have hp0_le : p0 ≤ (1 + f) / lam1 := by
      dsimp only [p0, lam1]; exact div_le_div_of_nonneg_right (by linarith only [hJ_pos]) (by linarith only [hε_pos])
    have h1δ_le : 1 - δ ≤ h * M * p0 * R := by
      have h1 : u * N0 + n * D0 ≤ (u * j0 + n) * p0 * w / j0 := by
        have hN0_le_j0D0 : N0 ≤ j0 * D0 := (div_le_iff₀ hD0_pos).mp hj_le_j0
        have hn_np : n ≤ 0 := by dsimp only [n]; linarith only [hk_ge]
        have h_j0 : j0 * (u * N0 + n * D0) ≤ (u * j0 + n) * N0 := by nlinarith only [hN0_le_j0D0, hn_np]
        have h_w : (u * j0 + n) * N0 ≤ (u * j0 + n) * (p0 * w) := mul_le_mul_of_nonneg_left hN0_le huj0n_p.le
        rw [le_div_iff₀ hj0_p]; linarith only [h_j0, h_w]
      have h2 : Hk * (u * (w / R) + n * w) ≤ Hk * (u * x_ + n * w) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hx_lb, hu_pos]) hHk_pos.le
      have h3 : u * (w / R) + n * w = T * w / R := by dsimp only [T, Δ, n]; field_simp [hR_pos.ne']; ring
      have h4 : h * M * (u * N0 + n * D0) ≤ h * M * ((u * j0 + n) * p0 * w / j0) :=
        mul_le_mul_of_nonneg_left h1 (mul_pos H.hh hM_pos).le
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
      have hDQ_p0 := le_of_mul_le_mul_left h6 hw_pos
      have hlam17_1 : Hk * (u * j0 + n) ≤ Hk * (k * T * j0) := by
        have h1' := hlam17.2
        have hHk_eq : k * (1 - δ + h * f - h * f) + h * f = Hk := by dsimp only [Hk]; ring
        change (k * (1 - δ + h * f - h * f) + h * f) / (k * Hsc) ≤
          (k * (1 - δ + h * f - h * f) + h * f) * (R - (k * R - u)) * min 1 (k / u) /
            (Hsc * (u * min 1 (k / u) + (1 - k))) at h1'
        rw [hHk_eq] at h1'
        rw [div_le_div_iff₀ (mul_pos H.hk hH_pos) (mul_pos hH_pos huj0n_p)] at h1'
        exact le_of_mul_le_mul_left (by dsimp only [T, n, j0]; linarith only [h1']) hH_pos
      have h1' : Hk * (u * j0 + n) ≤ k * (h * M * (u * j0 + n) * p0 * R) := by
        linarith only [hlam17_1, mul_le_mul_of_nonneg_left hDQ_p0 H.hk.le]
      have h2' : Hk ≤ k * (h * M * p0 * R) := le_of_mul_le_mul_right (by linarith only [h1']) huj0n_p
      exact le_of_mul_le_mul_left (by dsimp only [Hk] at h2'; linarith only [h2', mul_pos H.hh hf_pos]) H.hk
    have hMp0 : M * p0 ≤ 1 + f := by
      calc M * p0 ≤ lam1 * ((1 + f) / lam1) := mul_le_mul hM_le hp0_le hp0_pos.le (by dsimp only [lam1]; linarith only [hε_pos])
        _ = 1 + f := mul_div_cancel₀ _ (by dsimp only [lam1]; linarith only [hε_pos])
    have h1 := mul_le_mul_of_nonneg_right h1δ_le (by linarith only [hR_pos, hε_pos] : 0 ≤ R + ε)
    have h2 : h * (R + ε) * R * (M * p0) ≤ h * (R + ε) * R * (1 + f) :=
      mul_le_mul_of_nonneg_left hMp0 (mul_nonneg (mul_nonneg H.hh.le (by linarith only [hR_pos, hε_pos])) hR_pos.le)
    have h3 : (1 - δ) * (R + ε) ≤ h * (R + ε) * (1 + f) * R :=
      calc (1 - δ) * (R + ε) ≤ h * M * p0 * R * (R + ε) := h1
        _ = h * (R + ε) * R * (M * p0) := by ring
        _ ≤ h * (R + ε) * R * (1 + f) := h2
        _ = h * (R + ε) * (1 + f) * R := by ring
    rwa [← hR_eq] at h3
  obtain ⟨hε_lb_b, hε_ub_b, ha_lb_b, hR_ub_b, hk_ub_b⟩ :=
    k1_boot_band H.ha ha_lt28 H.hh hh1 hε_pos hε_lt01 hR_lb hk_ge hΔ_pos hΔ_lt1
      hb1_nn hb1_le_Δ hR_ge_db hf_pos hf_le_ε_b hJ_pos (by linarith only [hax_lb, hx_pos, hw_ub])
      hJ_R_b hR_eq hAK' h27 hδ_le_b h1δ_ae_b h28_raw
  -- (31)-(33) bounds for k1_needle_close via (Y - Q).P ≤ 0 and (X - Q).(Y - Q) ≤ 0
  have hQY_eq2 : ⟪x 6 - x 1, Y_v⟫ / YY = s * ν + t := by
    have hQ0 : x 6 - x 1 = s • X + t • Y_v := by
      dsimp only [X, Y_v]; rw [N.x6, N.x1, N.x4, N.x5]; simp only [nfP]; module
    rw [hQ0, inner_add_left, real_inner_smul_left, real_inner_smul_left, hXY,
        show ⟪Y_v, Y_v⟫ = YY from rfl]; field_simp [hYY_ne]
  have hCP_proj : (1 - (s * ν + t)) * w ≤ lam1 * D_ := by
    have hYQ_B : x 5 - x 6 = (-lam1) • B + (1 - (s * ν + t)) • Y_v := by
      have h1 : x 5 - x 6 = Y_v - (x 6 - x 1) := by dsimp only [Y_v]; module
      have h2 : lam1 * x_ + (t - E - f) = s * ν + t := by
        rw [hf_eq]; dsimp only [lam1, x_, ε, eps_of]; field_simp [hs1_ne]; ring
      rw [h1, hQ_eq, hF_eq, ← h2]; module
    have hBP : ⟪B, P⟫ = D_ * YY := by
      rw [hP_H, inner_add_right, real_inner_smul_right, hBY, mul_zero, add_zero]
      exact (div_mul_cancel₀ _ hYY_ne).symm
    have h1 := hCP_raw
    rw [hYQ_B, inner_add_left, real_inner_smul_left, real_inner_smul_left, hBP, hYP] at h1
    have hdiv := div_le_div_of_nonneg_right h1 hYY_pos.le
    rw [zero_div] at hdiv
    have hL : (-lam1 * (D_ * YY) + (1 - (s * ν + t)) * (w * YY)) / YY =
        (1 - (s * ν + t)) * w - lam1 * D_ := by field_simp [hYY_ne]; ring
    linarith only [hdiv, hL]
  have hDw_lb_b : (916 : ℝ) / 1000 < D_ / w := by
    have hQY_le_v : s * ν + t ≤ v := by
      linarith only [hax_lb, show x_ + (t - E) = w + (s * ν + t - v) by dsimp only [x_, w]; ring]
    have h1 : (1 - 1 / a) * w ≤ lam1 * D_ := by
      have h2 : 1 - 1 / a ≤ 1 - (s * ν + t) := by linarith only [hQY_le_v, hv_le]
      exact (mul_le_mul_of_nonneg_right h2 hw_pos.le).trans hCP_proj
    have hlam1_p : 0 < lam1 := by dsimp only [lam1]; linarith only [hε_pos]
    have h2 : (1 - 1 / a) / lam1 ≤ D_ / w := by
      rw [div_le_div_iff₀ hlam1_p hw_pos]; linarith only [h1]
    have h3 : (916 : ℝ) / 1000 < (1 - 1 / a) / lam1 := by
      rw [lt_div_iff₀ hlam1_p]
      have h1a : 1 / a < 1 / ((224 : ℝ) / 10) := div_lt_div_of_pos_left one_pos (by norm_num) ha_lb_b
      dsimp only [lam1]; nlinarith only [h1a, hε_ub_b]
    exact h3.trans_le h2
  have hN_le_D_b : N_ ≤ D_ := by
    have hYB : ⟪Y_v, B⟫ = 0 := by rw [real_inner_comm]; exact hBY
    have hXQ' : x 4 - x 6 = -B + (-(x_ + (t - E))) • Y_v := by
      have : x 4 - x 6 = X - (x 6 - x 1) := by dsimp only [X]; module
      rw [this, hX_eq, hQ_eq, hF_eq]
      have h1' : ε - lam1 = -1 := by dsimp only [lam1]; ring
      have h2' : -f - (t - E - f) = -(t - E) := by ring
      calc ε • (B + x_ • Y_v) - f • Y_v - (lam1 • (B + x_ • Y_v) + (t - E - f) • Y_v)
          = (ε - lam1) • B + ((ε - lam1) * x_ + (-f - (t - E - f))) • Y_v := by module
        _ = -B + (-(x_ + (t - E))) • Y_v := by rw [h1', h2']; module
    have hYQ' : x 5 - x 6 = (-lam1) • B + (1 - (s * ν + t)) • Y_v := by
      have h1 : x 5 - x 6 = Y_v - (x 6 - x 1) := by dsimp only [Y_v]; module
      have h2 : lam1 * x_ + (t - E - f) = s * ν + t := by
        rw [hf_eq]; dsimp only [lam1, x_, ε, eps_of]; field_simp [hs1_ne]; ring
      rw [h1, hQ_eq, hF_eq, ← h2]; module
    have hexp : ⟪-B + (-(x_ + (t - E))) • Y_v, (-lam1) • B + (1 - (s * ν + t)) • Y_v⟫ =
        lam1 * ⟪B, B⟫ - (x_ + (t - E)) * (1 - (s * ν + t)) * YY := by
      rw [inner_add_left, inner_add_right, inner_add_right, inner_neg_left,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, inner_neg_left,
          hBY, hYB, show ⟪Y_v, Y_v⟫ = YY from rfl]; ring
    have hBC := hBC_raw
    rw [hXQ', hYQ', hexp] at hBC
    have hdiv := div_le_div_of_nonneg_right hBC hYY_pos.le
    rw [zero_div] at hdiv
    have h1 : lam1 * N_ ≤ (x_ + (t - E)) * (1 - (s * ν + t)) := by
      dsimp only [N_]
      have : (lam1 * ⟪B, B⟫ - (x_ + (t - E)) * (1 - (s * ν + t)) * YY) / YY =
          lam1 * (⟪B, B⟫ / YY) - (x_ + (t - E)) * (1 - (s * ν + t)) := by field_simp [hYY_ne]
      linarith only [hdiv, this]
    have h1Q_nn : 0 ≤ 1 - (s * ν + t) := by nlinarith only [H.hs, hnu_neg, ht]
    have hlam1_p : 0 < lam1 := by dsimp only [lam1]; linarith only [hε_pos]
    exact le_of_mul_le_mul_left (h1.trans ((mul_le_mul_of_nonneg_right hax_lb h1Q_nn).trans
      (by linarith only [hCP_proj]))) hlam1_p
  have hD_pos_b : 0 < D_ := lt_of_lt_of_le hN_pos hN_le_D_b
  have hRD_le_L_b : R * D_ ≤ L_ := by
    have : 0 ≤ (σ + τ) * w := mul_nonneg (by linarith only [hσ_nn, hτ_pos]) hw_pos.le
    linarith only [hL_lb, this]
  have hXP_b : 0 < ⟪x 4 - x 1, x 3 - x 4⟫ / YY ∧ ⟪x 4 - x 1, x 3 - x 4⟫ / YY ≤ ε * D_ := by
    have hXP_eq : ⟪X, P⟫ / YY = ε * D0 - f * w := by
      rw [hX_eq, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hYP]
      dsimp only [D0]; field_simp [hYY_ne]
    have h1 : ⟪X, P⟫ / YY = ε * D_ - ε * w * (E - x_) := by
      rw [hXP_eq, hD0_eq, hf_eq]; ring
    constructor
    · -- X.P > 0 from hUY_raw + hCP_proj: X.P ≥ (1 - t) * w / s > 0
      have h1' : ⟪x 5 - x 6, P⟫ ≤ 0 := hCP_raw
      have hXQ_P : x 5 - x 6 = (1 - t) • Y_v - s • X := by
        dsimp only [X, Y_v]; rw [N.x5, N.x6, N.x4, N.x1]; simp only [nfP]; module
      rw [hXQ_P, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hYP] at h1'
      have hpos : 0 < (1 - t) * (w * YY) := mul_pos (by linarith only [ht]) (mul_pos hw_pos hYY_pos)
      have hXP_p : 0 < ⟪X, P⟫ := pos_of_mul_pos_right (by linarith only [h1', hpos]) H.hs.le
      exact div_pos hXP_p hYY_pos
    · rw [h1]
      have hEx_nn : 0 ≤ E - x_ := by
        have : (s - 1) * ν < 0 := mul_neg_of_pos_of_neg hs1_pos hnu_neg
        dsimp only [x_]; linarith only [this]
      have hnn : 0 ≤ ε * w * (E - x_) := mul_nonneg (mul_nonneg hε_pos.le hw_pos.le) hEx_nn
      linarith only [hnn]
  have hz_lb_b : (969 : ℝ) / 1000 < z_val ∧ z_val ≤ 1 := by
    refine ⟨?_, hz_le1⟩
    have hστ_le : σ + τ ≤ ε * (R - 1) := by
      have h1 : (σ + τ) * w ≤ ε * (R * N_ - D_) := by linarith only [hL_lb, hL_ub]
      have h2 : ε * (R * N_ - D_) ≤ ε * (R - 1) * w := by
        have h3 : R * N_ - D_ ≤ (R - 1) * N_ := by linarith only [hN_le_D_b]
        have h4 : (R - 1) * N_ ≤ (R - 1) * w := mul_le_mul_of_nonneg_left hN_le_w (by linarith only [hR_lb])
        nlinarith only [h3, h4, hε_pos]
      exact le_of_mul_le_mul_right (h1.trans h2) hw_pos
    have h1z_eq : 1 - z_val = h * (σ + τ) := by
      dsimp only [z_val, τ, tau_of]; field_simp [H.hh.ne']; ring
    have h1R_nn : 0 ≤ 1 - 1 / R := by have : 1 / R < 1 := (div_lt_one hR_pos).mpr hR_lb; linarith only [this]
    have h1R_lt : 1 - 1 / R < 1 - 1 / ((22 : ℝ) / 10) := by
      linarith only [div_lt_div_of_pos_left one_pos hR_pos hR_ub_b]
    have h_ae2 : a * ε ^ 2 < 28 * ((42 : ℝ) / 1000) ^ 2 := by
      have hε2 : ε ^ 2 < ((42 : ℝ) / 1000) ^ 2 := by nlinarith only [hε_ub_b, hε_pos]
      exact (mul_lt_mul_of_pos_left hε2 H.ha).trans (mul_lt_mul_of_pos_right ha_lt28 (by norm_num))
    have h1z_le : 1 - z_val ≤ a * ε ^ 2 * (1 - 1 / R) := by
      rw [h1z_eq]
      have h1 : h * (σ + τ) ≤ h * ε * (R - 1) := by nlinarith only [hστ_le, H.hh]
      have h2 : h * R ≤ a * ε := by rw [hR_eq]; nlinarith only [H.hh, hε_pos]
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
  exact k1_needle_close N hN LtN H hh1 ht hs1 hYY_pos hε_lb_b hε_ub_b ha_lb_b ha_lt28
    hR_lb hR_ub_b hk_ge hk_ub_b hck hJ_pos hδ_pos hnu_neg ⟨hax_lb, hax_ub⟩
    (by change (⟪x 3 - x 1, x 5 - x 1⟫ - ⟪x 4 - x 1, x 5 - x 1⟫) / YY ≤ 1 / a; rw [sub_div]; exact hw_ub)
    hDw_lb_b
    hN_le_w ⟨hN_pos, hD_pos_b, hN_le_D_b, hD_le_RN, hRD_le_L_b, hL_ub⟩
    hfar_proj hmov_proj hOAP_proj hXP_b hΔ_lt1 hT_pos hz_lb_b hv_le

end Minimality.H29.WallK1Wrap
