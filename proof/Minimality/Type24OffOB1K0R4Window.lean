module

public import Minimality.Type24OffOB1K0G1Split
public import Minimality.Type24OffOB1K0FaceChordR4

/-!
# Type24OffOB1K0R4Window

K0 regime R4 window chain: frame lemmas k0R4_pq, k0r4w_fac2, k0R4_b1c1, oblique B2 identity k0r4w_B2; k0R4_window_gen (s < 1, b2 < 1 via k0fcR4_L4) and k0R4_window_S (s = 1, DK = 0, a1 < 1 via k0fcR4_L1), both Gen.AnyFaceChord in the K0Ch64 frame.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.OSpec Minimality.T24.K0fc

namespace Minimality.T24.K0fc

variable {x : Fin 7 → ℝ³}

/-! ### Frame lemmas -/

theorem k0R4_pq (h3 : K0Orth3 x) (hα : 0 < ⟪x 0 - x 4, x 0 - x 4⟫)
    (hβ : 0 < ⟪x 3 - x 4, x 3 - x 4⟫) {s t p q : ℝ}
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht1 : 1 < t) (hs1 : s ≤ 1) :
    t * q = 1 ∧ t * p = s + t - 1 ∧ 0 < q ∧ q < 1 ∧ 0 < p ∧ p ≤ 1 ∧ 1 < p + q ∧
      (s < 1 → p < 1) ∧ (s = 1 → p = 1) := by
  have hd' : (x 3 - x 4) - (x 0 - x 4) = (-s + t * (p - 1)) • (x 0 - x 4) + (t * q) • (x 3 - x 4) := by
    have := hdec
    rw [show x 3 - x 0 = (x 3 - x 4) - (x 0 - x 4) by abel, show x 4 - x 0 = -(x 0 - x 4) by abel,
      show x 5 - x 0 = (x 5 - x 4) - (x 0 - x 4) by abel, hx5] at this
    rw [this]; module
  obtain ⟨c1, d1⟩ := k0ws_dec_coef _ _ h3.1 hα hβ _ _ hd'
  have ht0 : 0 < t := by linarith
  have e1 : t * p = s + t - 1 := by linarith
  have hq0 : 0 < q := (pos_iff_pos_of_mul_pos (by rw [d1]; norm_num : 0 < t * q)).1 ht0
  have hp0 : 0 < p := (pos_iff_pos_of_mul_pos (by rw [e1]; linarith : 0 < t * p)).1 ht0
  refine ⟨d1, e1, hq0, ?_, hp0, ?_, ?_, ?_, ?_⟩
  · by_contra h; push Not at h; nlinarith
  · by_contra h; push Not at h; nlinarith
  · by_contra h; push Not at h; nlinarith only [c1, d1, hs, mul_le_mul_of_nonneg_left h ht0.le]
  · intro h; by_contra h'; push Not at h'; nlinarith
  · intro h
    have : t * p = t * 1 := by rw [e1, h]; ring
    exact mul_left_cancel₀ ht0.ne' this

private theorem k0r4w_fac2 (F : S0xFac 9 s0x_S24 x) (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4)) :
    0 < -a1 * g * q + a2 * c1 * q + b1 * g * p - b1 * g - b2 * c1 * p + b2 * c1 - c1 * q + g * q ∧
    0 < a1 * g * q - a1 * g - a2 * c1 * q + a2 * c1 - b1 * g * p + b2 * c1 * p - c1 * p + g * p := by
  have hx5' : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    rw [hx5]; simp
  have hF04 := (k0ws_fac F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5).1
  have hp := k0fc_coefA F 5 p q 0 hx5' (by decide)
  have hg := k0fc_coefC F 2 a2 b2 g hx2 (by decide)
  have m14 := F.neg 0 4 (by decide)
  have m15 := F.neg 0 5 (by decide)
  have K1 := k0fc_f_lin F 0 1 a1 b1 c1 hx1
  have K2 := k0fc_f_lin F 0 2 a2 b2 g hx2
  have K5 := k0fc_f_lin F 0 5 p q 0 hx5'
  rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide)] at K1
  rw [F.zero 0 2 (by decide), F.zero 0 0 (by decide)] at K2
  rw [F.zero 0 0 (by decide)] at K5
  have f3 : (b2 * c1 - b1 * g) * F.f 0 (x 3) =
      (-a1 * g + a2 * c1 - b1 * g + b2 * c1 - c1 + g) * F.f 0 (x 4) := by
    linear_combination g * K1 - c1 * K2
  have e5 : (b2 * c1 - b1 * g) * F.f 0 (x 5) =
      (-a1 * g * q + a2 * c1 * q + b1 * g * p - b1 * g - b2 * c1 * p + b2 * c1 - c1 * q + g * q)
        * F.f 0 (x 4) := by
    linear_combination (b2 * c1 - b1 * g) * K5 + q * f3
  have hF05 := k0ws_key hF04 m15 m14 e5
  have M1 := k0fc_f_lin F 6 1 a1 b1 c1 hx1
  have M2 := k0fc_f_lin F 6 2 a2 b2 g hx2
  have M5 := k0fc_f_lin F 6 5 p q 0 hx5'
  rw [F.zero 6 3 (by decide)] at M1
  rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide)] at M2
  rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide)] at M5
  have e1 : (p * g) * F.f 6 (x 1) = (a1 * g * q - a1 * g - a2 * c1 * q + a2 * c1 - b1 * g * p
      + b2 * c1 * p - c1 * p + g * p) * F.f 6 (x 4) := by
    linear_combination (p * g) * M1 - (c1 * p) * M2 + (c1 * a2 - a1 * g) * M5
  exact ⟨hF05, k0ws_key (mul_pos hp hg) (F.neg 6 1 (by decide)) (F.neg 6 4 (by decide)) e1⟩

theorem k0R4_b1c1 {a1 b1 c1 p q : ℝ} (hB2 : a1 * (1 - q) + p * (b1 + c1 - 1) < 0) (ha1 : 0 < a1)
    (hq : q < 1) (hp : 0 < p) : b1 + c1 < 1 := by
  by_contra h; push Not at h
  nlinarith only [hB2, mul_pos ha1 (sub_pos.2 hq), mul_nonneg hp.le (sub_nonneg.2 h)]

/-! ### Oblique layer -/

private theorem k0r4w_obl2 {x : Fin 7 → ℝ³} (hD : det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) ≠ 0)
    (a1 b1 c1 a2 b2 g : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (v : Fin 7) (A B C : ℝ)
    (hv : x v - x 4 = A • (x 0 - x 4) + B • (x 3 - x 4) + C • (x 6 - x 4)) :
    oblX2 x v = k0ws_cd (1 - a1) (-b1) (-c1) (A - a1) (B - b1) (C - c1) (-a1) (-b1) (1 - c1) /
        k0ws_cd (1 - a1) (-b1) (-c1) (a2 - a1) (b2 - b1) (g - c1) (-a1) (-b1) (1 - c1) := by
  have hvx : x v - x 1 = (A - a1) • (x 0 - x 4) + (B - b1) • (x 3 - x 4) + (C - c1) • (x 6 - x 4) := by
    rw [show x v - x 1 = (x v - x 4) - (x 1 - x 4) by abel, hv, hx1]; module
  have h2 : x 2 - x 1 = (a2 - a1) • (x 0 - x 4) + (b2 - b1) • (x 3 - x 4) + (g - c1) • (x 6 - x 4) := by
    rw [show x 2 - x 1 = (x 2 - x 4) - (x 1 - x 4) by abel, hx2, hx1]; module
  have h6 : x 6 - x 1 = (-a1) • (x 0 - x 4) + (-b1) • (x 3 - x 4) + (1 - c1) • (x 6 - x 4) := by
    rw [show x 6 - x 1 = (x 6 - x 4) - (x 1 - x 4) by abel, hx1]; module
  have h0 : x 0 - x 1 = (1 - a1) • (x 0 - x 4) + (-b1) • (x 3 - x 4) + (-c1) • (x 6 - x 4) := by
    rw [show x 0 - x 1 = (x 0 - x 4) - (x 1 - x 4) by abel, hx1]; module
  simp only [oblX2, det24, k0ws_vol3]
  rw [hvx, h2, h6, h0, k0ws_det3_coord, k0ws_det3_coord, mul_div_mul_left _ _ hD]

theorem k0r4w_B2 {x : Fin 7 → ℝ³} (hD : det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) ≠ 0)
    (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (hF06 : 0 < a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2) :
    oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 =
      -(a1 * (1 - q) + p * (b1 + c1 - 1)) / (a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2) := by
  have o03 := (k0ws_obl_gen hD a1 b1 c1 a2 b2 g hx1 hx2 3 0 1 0 (by simp)).1
  have o05 := (k0ws_obl_gen hD a1 b1 c1 a2 b2 g hx1 hx2 5 p q 0 (by rw [hx5]; simp)).1
  have o23 := k0r4w_obl2 hD a1 b1 c1 a2 b2 g hx1 hx2 3 0 1 0 (by simp)
  have o25 := k0r4w_obl2 hD a1 b1 c1 a2 b2 g hx1 hx2 5 p q 0 (by rw [hx5]; simp)
  obtain ⟨F6, hF6⟩ : ∃ F6 : ℝ, F6 = a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2 := ⟨_, rfl⟩
  have hDe : k0ws_cd (1 - a1) (-b1) (-c1) (a2 - a1) (b2 - b1) (g - c1) (-a1) (-b1) (1 - c1) = -F6 := by
    rw [hF6]; simp only [k0ws_cd]; ring
  have hne : F6 ≠ 0 := by rw [hF6]; exact hF06.ne'
  rw [o03, o05, o23, o25, hDe, ← hF6]
  field_simp
  rw [hF6]
  simp only [k0ws_cd]
  ring

/-! ### Choice lemmas -/

/-! ### L4 window (s < 1) -/

private theorem k0r4w_L4win (a1 b1 c1 a2 b2 g p q : ℝ) (ha1 : 0 < a1) (hb1 : 0 < b1) (hc1 : 0 < c1)
    (ha2 : 0 < a2) (hg : 0 < g) (hq0 : 0 < q) (hq1 : q < 1)
    (hb1c1 : b1 + c1 < 1) (hqb2 : q ≤ b2) (hb2l : b2 < 1)
    (hF05 : 0 < -a1 * g * q + a2 * c1 * q + b1 * g * p - b1 * g - b2 * c1 * p + b2 * c1 - c1 * q + g * q)
    (hF61 : 0 < a1 * g * q - a1 * g - a2 * c1 * q + a2 * c1 - b1 * g * p + b2 * c1 * p - c1 * p + g * p)
    (hF66 : 0 < -a2 * q + a2 + b2 * p + g * p - p) (hpq : 1 < p + q) :
    ∃ lo hi : ℝ, 0 ≤ lo ∧ lo < hi ∧ ∀ m : ℝ, lo < m → m < hi →
      0 < m ∧ q * (a1 - 1) - (p - 1) * b1 < q * c1 * m ∧
      q * (a2 - 1) - (p - 1) * b2 < q * g * m ∧
      a1 * (1 - q) - p * (1 - b1) < (1 - q) * c1 * m ∧
      a2 * (1 - q) - p * (1 - b2) < (1 - q) * g * m ∧
      (b1 + c1 - 1) * m < a1 ∧ (b2 + g - 1) * m < a2 := by
  have hq1' : 0 < 1 - q := sub_pos.2 hq1
  have hqq : 0 < (1 - q) * g := mul_pos hq1' hg
  have main : ∀ m : ℝ, max 0 ((a2 * (1 - q) - p * (1 - b2)) / ((1 - q) * g)) < m →
      0 < m ∧ q * (a1 - 1) - (p - 1) * b1 < q * c1 * m ∧
      q * (a2 - 1) - (p - 1) * b2 < q * g * m ∧
      a1 * (1 - q) - p * (1 - b1) < (1 - q) * c1 * m ∧
      a2 * (1 - q) - p * (1 - b2) < (1 - q) * g * m ∧ (b1 + c1 - 1) * m < a1 := by
    intro m hm
    have hm0 : 0 < m := lt_of_le_of_lt (le_max_left _ _) hm
    have h53 : (a2 * (1 - q)  - p * (1 - b2)) / ((1 - q) * g) < m := lt_of_le_of_lt (le_max_right _ _) hm
    have E53_2 : a2 * (1 - q) - p * (1 - b2) < (1 - q) * g * m := by
      have := (div_lt_iff₀ hqq).1 h53
      linarith
    have E05_2 : q * (a2 - 1) - (p - 1) * b2 < q * g * m := by
      have h1 : (q * (a2 - 1) - (p - 1) * b2) * (1 - q) =
          (a2 * (1 - q) - p * (1 - b2)) * q + (q - b2) * (p + q - 1) := by ring
      have h2 : (q - b2) * (p + q - 1) ≤ 0 := by nlinarith only [hpq, hqb2]
      have h3 := mul_lt_mul_of_pos_right E53_2 hq0
      have : (q * (a2 - 1) - (p - 1) * b2) * (1 - q) < (q * g * m) * (1 - q) := by nlinarith only [h2, h3]
      exact lt_of_mul_lt_mul_right this hq1'.le
    refine ⟨hm0, ?_, E05_2, ?_, E53_2, ?_⟩
    · have hid : (q * (a1 - 1) - (p - 1) * b1) * g =
          (q * (a2 - 1) - (p - 1) * b2) * c1 - (-a1 * g * q + a2 * c1 * q + b1 * g * p - b1 * g
            - b2 * c1 * p + b2 * c1 - c1 * q + g * q) := by ring
      have h4 := mul_lt_mul_of_pos_left E05_2 hc1
      have : (q * (a1 - 1) - (p - 1) * b1) * g < (q * c1 * m) * g := by nlinarith only [h4, hF05]
      exact lt_of_mul_lt_mul_right this hg.le
    · have hid : (a1 * (1 - q) - p * (1 - b1)) * g =
          (a2 * (1 - q) - p * (1 - b2)) * c1 - (a1 * g * q - a1 * g - a2 * c1 * q + a2 * c1
            - b1 * g * p + b2 * c1 * p - c1 * p + g * p) := by ring
      have h4 := mul_lt_mul_of_pos_right E53_2 hc1
      have : (a1 * (1 - q) - p * (1 - b1)) * g < ((1 - q) * c1 * m) * g := by nlinarith only [h4, hF61]
      exact lt_of_mul_lt_mul_right this hg.le
    · nlinarith only [ha1, mul_pos hm0 (sub_pos.2 hb1c1)]
  by_cases hbg : 0 < b2 + g - 1
  · refine ⟨max 0 ((a2 * (1 - q) - p * (1 - b2)) / ((1 - q) * g)), a2 / (b2 + g - 1),
      le_max_left _ _, ?_, ?_⟩
    · refine max_lt (div_pos ha2 hbg) ?_
      rw [div_lt_div_iff₀ hqq hbg]
      have e : (a2 * (1 - q) - p * (1 - b2)) * (b2 + g - 1) - a2 * ((1 - q) * g) =
          -((1 - b2) * (-a2 * q + a2 + b2 * p + g * p - p)) := by ring
      nlinarith only [mul_pos (sub_pos.2 hb2l) hF66]
    · intro m hm1 hm2
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := main m hm1
      exact ⟨h1, h2, h3, h4, h5, h6, (lt_div_iff₀ hbg).1 hm2 |> fun h => by linarith⟩
  · refine ⟨max 0 ((a2 * (1 - q) - p * (1 - b2)) / ((1 - q) * g)),
      max 0 ((a2 * (1 - q) - p * (1 - b2)) / ((1 - q) * g)) + 1, le_max_left _ _, by linarith, ?_⟩
    intro m hm1 _
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := main m hm1
    refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
    nlinarith only [ha2, mul_nonneg (neg_nonneg.2 (not_lt.1 hbg)) h1.le]

/-! ### The window theorem for s < 1 -/

set_option maxHeartbeats 1000000 in
theorem k0R4_window_gen (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht1 : 1 < t) (hs1 : s < 1)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hDK : k0DK x ≤ 0)
    (hB2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hb2 : oblX0 x 4 < t * (oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)) :
    Gen.AnyFaceChord F := by
  have h3 := k0Orth3_of_frame hc hRA hdec
  obtain ⟨a1, b1, c1, a2, b2, g, p, q, hx1, hx2, hx5⟩ := k0vb_coords F hc hRA hdec
  obtain ⟨hα, hβ, hD⟩ := k0fc_frame_facts F h3
  have hγ := k0fc_pos_inner (sub_ne_zero.mpr (k0fc_ne_of_facet F 1 6 4 (by decide) (by decide)))
  obtain ⟨htq, htp, hq0, hq1, hp0, hp1, hpq, hps, hpS⟩ := k0R4_pq h3 hα hβ hx5 hdec hs ht1 hs1.le
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq'⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨mu, ha2, hb2'⟩ := k0vb_mu_of_kJ F h3 a2 b2 g p q hx2 hx5 pp hkJ
  have hmu : x 2 - x 4 = mu • (x 5 - x 4) + g • (x 6 - x 4) := by
    rw [hx2, hx5, ha2, hb2']; module
  have hDKe := k0_mu_DK F hmu
  obtain ⟨hF04, hF06, hF03, hF13, hF54, hF71, hF66⟩ := k0ws_fac F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨hF05, hF61⟩ := k0r4w_fac2 F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  have hmu1 : 1 ≤ mu := by
    by_contra h; push Not at h
    nlinarith only [hDK, hDKe, mul_pos (sub_pos.2 h) hB3]
  have hmuB : mu * (oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) = oblX0 x 4 := by
    unfold k0DK at hDKe; linear_combination hDKe
  have hmut : mu < t := by
    by_contra h; push Not at h
    nlinarith only [hb2, hmuB, mul_nonneg (sub_nonneg.2 h) hB3.le]
  have hb2lt : b2 < 1 := by
    rw [hb2']; nlinarith only [htq, mul_pos (sub_pos.2 hmut) hq0]
  have hqb2 : q ≤ b2 := by rw [hb2']; nlinarith only [mul_nonneg (sub_nonneg.2 hmu1) hq0.le]
  have hB2' : 0 < -(a1 * (1 - q) + p * (b1 + c1 - 1)) / (a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2) := by
    rw [← k0r4w_B2 hD a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hF06]; exact hB2
  have hnum : 0 < -(a1 * (1 - q) + p * (b1 + c1 - 1)) := by
    by_contra hneg; push Not at hneg
    have := div_nonpos_of_nonpos_of_nonneg hneg hF06.le
    linarith
  have hb1c1 : b1 + c1 < 1 := k0R4_b1c1 (by linarith) pa1 hq1 pp
  obtain ⟨lo, hi, hlo, hlohi, hW⟩ := k0r4w_L4win a1 b1 c1 a2 b2 g p q pa1 pb1 pc1 pa2 pg hq0
    hq1 hb1c1 hqb2 hb2lt hF05 hF61 hF66 hpq
  obtain ⟨m, hm1, hm2, t1, t2, -⟩ := k0fc4_avoid3 lo hi hlohi (-⟪x 6 - x 4, x 6 - x 4⟫)
    ⟪x 0 - x 4, x 0 - x 4⟫ (-⟪x 6 - x 4, x 6 - x 4⟫) (⟪x 0 - x 4, x 0 - x 4⟫ * p) 1 0
    (Or.inr hα.ne') (Or.inr (mul_ne_zero hα.ne' pp.ne')) (Or.inl one_ne_zero)
  obtain ⟨hm0, E05_1, E05_2, E53_1, E53_2, E36_1, E36_2⟩ := hW m hm1 hm2
  have hp1' : p < 1 := hps hs1
  exact k0fcR4_L4 F h3 hx1 hx2 hx5 hm0 hq1 hp1'.ne E05_1 E05_2 E53_1 E53_2 E36_1 E36_2
    (fun h => t1 (by linarith)) (fun h => t2 (by linarith))
    (fun h => absurd h (not_lt.2 hp1'.le))

/-! ### The window theorem for s = 1, DK = 0 -/

end Minimality.T24.K0fc
