module

public import Minimality.Type24OffOB1K0FaceChord4

/-!
# Type24OffOB1K0G1Window

K0 G1 subtype window chain: for the G1 subtype (1 <= a1, 1 < g, t < 1, s <= 1) the facet-3 face-chord window in the free parameter lam is nonempty whenever oblX6 x 3 <= oblX6 x 4 or oblX6 x 5 < oblX6 x 3; the letters k0fcG1_R1lam / k0fcG1_R1lam_hi then give Gen.AnyFaceChord. Statements k0ws_fac, k0ws_pq, k0ws_obl_vals, k0ws_a4, k0ws_facts, k0ws_W123, k0ws_depth_hi, k0ws_window, k0ws_choose, k0G1_window_sub.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.OSpec Minimality.T24.K0fc

namespace Minimality.T24.K0fc

theorem k0ws_key {u w x y : ℝ} (hu : 0 < u) (hx : x < 0) (hy : y < 0) (h : u * x = w * y) : 0 < w := by
  by_contra hw; push Not at hw
  nlinarith [mul_pos hu (neg_pos.2 hx), mul_nonneg (neg_nonneg.2 hw) (neg_nonneg.2 hy.le)]

theorem k0ws_fac {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4)) :
    0 < b2 * c1 - b1 * g ∧ 0 < a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2 ∧
    0 < -a1 * g + a2 * c1 - b1 * g + b2 * c1 - c1 + g ∧ 0 < a1 + b1 + c1 - 1 ∧
    0 < a1 * b2 - a2 * b1 ∧
    0 < a1 * b2 + a1 * g - a1 - a2 * b1 - a2 * c1 + a2 ∧ 0 < -a2 * q + a2 + b2 * p + g * p - p := by
  have hx5' : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    rw [hx5]; simp
  have hb1 := k0fc_coefB F 1 a1 b1 c1 hx1 (by decide)
  have hb2 := k0fc_coefB F 2 a2 b2 g hx2 (by decide)
  have ha2 := k0fc_coefA F 2 a2 b2 g hx2 (by decide)
  -- facet 1 = {0,1,6}
  have n13 := F.neg 1 3 (by decide)
  have n14 := F.neg 1 4 (by decide)
  have n12 := F.neg 1 2 (by decide)
  have L1 := k0fc_f_lin F 1 1 a1 b1 c1 hx1
  have L2 := k0fc_f_lin F 1 2 a2 b2 g hx2
  rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at L1
  rw [F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at L2
  have e1 : b1 * F.f 1 (x 3) = (a1 + b1 + c1 - 1) * F.f 1 (x 4) := by linarith [L1]
  have hF13 : 0 < a1 + b1 + c1 - 1 := k0ws_key hb1 n13 n14 e1
  have e2 : b1 * F.f 1 (x 2) = (a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2) * F.f 1 (x 4) := by
    linear_combination b1 * L2 + b2 * e1
  have hF06 : 0 < a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2 := k0ws_key hb1 n12 n14 e2
  -- facet 0 = {0,1,2}
  have m13 := F.neg 0 3 (by decide)
  have m14 := F.neg 0 4 (by decide)
  have m16 := F.neg 0 6 (by decide)
  have K1 := k0fc_f_lin F 0 1 a1 b1 c1 hx1
  have K2 := k0fc_f_lin F 0 2 a2 b2 g hx2
  rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide)] at K1
  rw [F.zero 0 2 (by decide), F.zero 0 0 (by decide)] at K2
  have f6 : (a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2) * F.f 0 (x 4) =
      (b2 * c1 - b1 * g) * F.f 0 (x 6) := by linear_combination b2 * K1 - b1 * K2
  have hF04 : 0 < b2 * c1 - b1 * g := k0ws_key hF06 m14 m16 f6
  have f3 : (b2 * c1 - b1 * g) * F.f 0 (x 3) =
      (-a1 * g + a2 * c1 - b1 * g + b2 * c1 - c1 + g) * F.f 0 (x 4) := by
    linear_combination g * K1 - c1 * K2
  have hF03 : 0 < -a1 * g + a2 * c1 - b1 * g + b2 * c1 - c1 + g := k0ws_key hF04 m13 m14 f3
  -- facet 5 = {1,2,6}
  have o10 := F.neg 5 0 (by decide)
  have o14 := F.neg 5 4 (by decide)
  have J1 := k0fc_f_lin F 5 1 a1 b1 c1 hx1
  have J2 := k0fc_f_lin F 5 2 a2 b2 g hx2
  rw [F.zero 5 1 (by decide), F.zero 5 6 (by decide)] at J1
  rw [F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at J2
  have f5 : (a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2) * F.f 5 (x 4) =
      (a1 * b2 - a2 * b1) * F.f 5 (x 0) := by linear_combination b2 * J1 - b1 * J2
  have hF54 : 0 < a1 * b2 - a2 * b1 := k0ws_key hF06 o14 o10 f5
  -- facet 7 = {2,3,6}
  have p10 := F.neg 7 0 (by decide)
  have p11 := F.neg 7 1 (by decide)
  have p14 := F.neg 7 4 (by decide)
  have p15 := F.neg 7 5 (by decide)
  have I1 := k0fc_f_lin F 7 1 a1 b1 c1 hx1
  have I2 := k0fc_f_lin F 7 2 a2 b2 g hx2
  have I5 := k0fc_f_lin F 7 5 p q 0 hx5'
  rw [F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at I1 I5
  rw [F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at I2
  have g1 : a2 * F.f 7 (x 1) = (a1 * b2 + a1 * g - a1 - a2 * b1 - a2 * c1 + a2) * F.f 7 (x 4) := by
    linear_combination a2 * I1 - a1 * I2
  have hF71 : 0 < a1 * b2 + a1 * g - a1 - a2 * b1 - a2 * c1 + a2 := k0ws_key ha2 p11 p14 g1
  have g5 : a2 * F.f 7 (x 5) = (-a2 * q + a2 + b2 * p + g * p - p) * F.f 7 (x 4) := by
    linear_combination a2 * I5 - p * I2
  have hF66 : 0 < -a2 * q + a2 + b2 * p + g * p - p := k0ws_key ha2 p15 p14 g5
  exact ⟨hF04, hF06, hF03, hF13, hF54, hF71, hF66⟩

theorem k0ws_dec_coef (e0 e3 : ℝ³) (h03 : ⟪e0, e3⟫ = 0) (hα : 0 < ⟪e0, e0⟫) (hβ : 0 < ⟪e3, e3⟫)
    (c d : ℝ) (h : e3 - e0 = c • e0 + d • e3) : c = -1 ∧ d = 1 := by
  have h30 : ⟪e3, e0⟫ = 0 := by rw [real_inner_comm]; exact h03
  have h1 := congrArg (fun v => ⟪v, e0⟫) h
  have h2 := congrArg (fun v => ⟪v, e3⟫) h
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, h03, h30] at h1 h2
  refine ⟨?_, ?_⟩
  · have : (c + 1) * ⟪e0, e0⟫ = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hα.ne'
  · have : (d - 1) * ⟪e3, e3⟫ = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hβ.ne'

theorem k0ws_pq {x : Fin 7 → ℝ³} (h3 : K0Orth3 x) (hα : 0 < ⟪x 0 - x 4, x 0 - x 4⟫)
    (hβ : 0 < ⟪x 3 - x 4, x 3 - x 4⟫) {s t p q : ℝ}
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht0 : 0 < t) (ht : t < 1) (hs1 : s ≤ 1) : 1 < q ∧ p ≤ 1 ∧ 1 < p + q := by
  have hd' : (x 3 - x 4) - (x 0 - x 4) = (-s + t * (p - 1)) • (x 0 - x 4) + (t * q) • (x 3 - x 4) := by
    have := hdec
    rw [show x 3 - x 0 = (x 3 - x 4) - (x 0 - x 4) by abel, show x 4 - x 0 = -(x 0 - x 4) by abel,
      show x 5 - x 0 = (x 5 - x 4) - (x 0 - x 4) by abel, hx5] at this
    rw [this]; module
  obtain ⟨c1, d1⟩ := k0ws_dec_coef _ _ h3.1 hα hβ _ _ hd'.symm.symm
  refine ⟨?_, ?_, ?_⟩
  · by_contra h; push Not at h; nlinarith only [ht, d1, ht0, h]
  · by_contra h; push Not at h; nlinarith only [hs1, c1, ht0, h]
  · by_contra h; push Not at h; nlinarith only [c1, d1, hs, ht0, ht, h]

def k0ws_cd (A1 B1 C1 A2 B2 C2 A3 B3 C3 : ℝ) : ℝ :=
  (B1 * C2 - C1 * B2) * A3 + (C1 * A2 - A1 * C2) * B3 + (A1 * B2 - B1 * A2) * C3

theorem k0ws_det3_coord (e0 e3 e6 : ℝ³) (A1 B1 C1 A2 B2 C2 A3 B3 C3 : ℝ) :
    det3 (A1 • e0 + B1 • e3 + C1 • e6) (A2 • e0 + B2 • e3 + C2 • e6) (A3 • e0 + B3 • e3 + C3 • e6) =
      det3 e0 e3 e6 * k0ws_cd A1 B1 C1 A2 B2 C2 A3 B3 C3 := by
  simp only [k0ws_cd, det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem k0ws_vol3 (a b c : ℝ³) : vol3 a b c = det3 a b c := by
  simp only [det3_expand, vol3]; ring

theorem k0ws_obl_gen {x : Fin 7 → ℝ³} (hD : det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) ≠ 0)
    (a1 b1 c1 a2 b2 g : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (v : Fin 7) (A B C : ℝ)
    (hv : x v - x 4 = A • (x 0 - x 4) + B • (x 3 - x 4) + C • (x 6 - x 4)) :
    oblX0 x v = k0ws_cd (A - a1) (B - b1) (C - c1) (a2 - a1) (b2 - b1) (g - c1) (-a1) (-b1) (1 - c1) /
        k0ws_cd (1 - a1) (-b1) (-c1) (a2 - a1) (b2 - b1) (g - c1) (-a1) (-b1) (1 - c1) ∧
    oblX6 x v = k0ws_cd (1 - a1) (-b1) (-c1) (a2 - a1) (b2 - b1) (g - c1) (A - a1) (B - b1) (C - c1) /
        k0ws_cd (1 - a1) (-b1) (-c1) (a2 - a1) (b2 - b1) (g - c1) (-a1) (-b1) (1 - c1) := by
  have hvx : x v - x 1 = (A - a1) • (x 0 - x 4) + (B - b1) • (x 3 - x 4) + (C - c1) • (x 6 - x 4) := by
    rw [show x v - x 1 = (x v - x 4) - (x 1 - x 4) by abel, hv, hx1]; module
  have h2 : x 2 - x 1 = (a2 - a1) • (x 0 - x 4) + (b2 - b1) • (x 3 - x 4) + (g - c1) • (x 6 - x 4) := by
    rw [show x 2 - x 1 = (x 2 - x 4) - (x 1 - x 4) by abel, hx2, hx1]; module
  have h6 : x 6 - x 1 = (-a1) • (x 0 - x 4) + (-b1) • (x 3 - x 4) + (1 - c1) • (x 6 - x 4) := by
    rw [show x 6 - x 1 = (x 6 - x 4) - (x 1 - x 4) by abel, hx1]; module
  have h0 : x 0 - x 1 = (1 - a1) • (x 0 - x 4) + (-b1) • (x 3 - x 4) + (-c1) • (x 6 - x 4) := by
    rw [show x 0 - x 1 = (x 0 - x 4) - (x 1 - x 4) by abel, hx1]; module
  constructor
  · simp only [oblX0, det24, k0ws_vol3]
    rw [hvx, h2, h6, h0, k0ws_det3_coord, k0ws_det3_coord, mul_div_mul_left _ _ hD]
  · simp only [oblX6, det24, k0ws_vol3]
    rw [hvx, h2, h6, h0, k0ws_det3_coord, k0ws_det3_coord, mul_div_mul_left _ _ hD]

theorem k0ws_obl_vals {x : Fin 7 → ℝ³} (hD : det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) ≠ 0)
    (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4)) :
    oblX0 x 4 = (a1 * b2 - a2 * b1) / (a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2) ∧
    oblX6 x 3 = (-a1 * g + a2 * c1 - b1 * g + b2 * c1 - c1 + g) /
      (a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2) ∧
    oblX6 x 4 = (b2 * c1 - b1 * g) / (a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2) ∧
    oblX6 x 5 = (-a1 * g * q + a2 * c1 * q + b1 * g * p - b1 * g - b2 * c1 * p + b2 * c1 - c1 * q + g * q) /
      (a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2) := by
  have v4 := k0ws_obl_gen hD a1 b1 c1 a2 b2 g hx1 hx2 4 0 0 0 (by simp)
  have v3 := k0ws_obl_gen hD a1 b1 c1 a2 b2 g hx1 hx2 3 0 1 0 (by simp)
  have v5 := k0ws_obl_gen hD a1 b1 c1 a2 b2 g hx1 hx2 5 p q 0 (by rw [hx5]; simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [v4.1]; simp only [k0ws_cd]; rw [← neg_div_neg_eq]; congr 1 <;> ring
  · rw [v3.2]; simp only [k0ws_cd]; rw [← neg_div_neg_eq]; congr 1 <;> ring
  · rw [v4.2]; simp only [k0ws_cd]; rw [← neg_div_neg_eq]; congr 1 <;> ring
  · rw [v5.2]; simp only [k0ws_cd]; rw [← neg_div_neg_eq]; congr 1 <;> ring

theorem k0ws_a4 (a1 b1 c1 a2 b2 g : ℝ) (hF06 : 0 < a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2)
    (h4 : 1 ≤ (a1 * b2 - a2 * b1) / (a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2)) :
    0 ≤ (1 - c1) * b2 + (g - 1) * b1 := by
  rw [le_div_iff₀ hF06] at h4
  linarith

private theorem k0ws_facts (a1 b1 c1 a2 b2 g : ℝ) (ha1 : 1 ≤ a1) (hb1 : 0 < b1) (hc1 : 0 < c1) (ha2 : 0 < a2)
    (hg : 1 < g) (hF04 : 0 < b2 * c1 - b1 * g)
    (hF03 : 0 < -a1 * g + a2 * c1 - b1 * g + b2 * c1 - c1 + g) (hF13 : 0 < a1 + b1 + c1 - 1)
    (hF54 : 0 < a1 * b2 - a2 * b1) (hA4 : 0 ≤ (1 - c1) * b2 + (g - 1) * b1) :
    c1 < g ∧ b1 < b2 ∧ 0 < (1 - c1) * a2 + (g - 1) * a1 ∧ a1 + b1 < a2 + b2 := by
  have hfar : c1 < g := by
    by_cases hc : c1 < 1
    · linarith
    · by_contra h; push Not at h
      have hc' : 1 < c1 := by linarith
      linarith only [mul_nonneg hc1.le hA4, mul_pos (sub_pos.2 hc') hF04,
        mul_nonpos_of_nonneg_of_nonpos hb1.le (sub_nonpos.2 h), hc1, hA4, hc', hF04, hb1, h]
  have hbb : b1 < b2 := by
    have h : 0 < c1 * (b2 - b1) := by linarith only [mul_pos hb1 (sub_pos.2 hfar), hF04, hb1, hfar]
    have := (pos_iff_pos_of_mul_pos h).1 hc1
    linarith
  have hy : 0 < (1 - c1) * a2 + (g - 1) * a1 := by
    by_cases hc : c1 ≤ 1
    · linarith only [mul_nonneg (sub_nonneg.2 hc) ha2.le, mul_pos (sub_pos.2 hg) (by linarith : (0:ℝ) < a1), ha1, hc, ha2, hg]
    · push Not at hc
      have h : 0 < b1 * ((1 - c1) * a2 + (g - 1) * a1) := by
        linarith only [mul_nonneg (by linarith : (0:ℝ) ≤ a1) hA4, mul_pos (sub_pos.2 hc) hF54,
          ha1, hA4, hc, hF54]
      exact (pos_iff_pos_of_mul_pos h).1 hb1
  refine ⟨hfar, hbb, hy, ?_⟩
  have h : 0 < (a1 + b1 + c1 - 1) * (a2 + b2 - a1 - b1) := by
    linarith only [mul_pos (by linarith : 0 < ((1 - c1) * a2 + (g - 1) * a1) + ((1 - c1) * b2 + (g - 1) * b1) )
      (by linarith : 0 < a1 + b1 - 1),
      mul_pos hF03 (by linarith : 0 < a1 + b1), hA4, hy, ha1, hb1, hF03]
  have := (pos_iff_pos_of_mul_pos h).1 hF13
  linarith

private theorem k0ws_W123 (α β lam a1 b1 c1 a2 b2 g : ℝ)
    (hF06 : 0 < a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2)
    (hF71 : 0 < a1 * b2 + a1 * g - a1 - a2 * b1 - a2 * c1 + a2)
    (hF03 : 0 < -a1 * g + a2 * c1 - b1 * g + b2 * c1 - c1 + g)
    (W012 : 0 < β * (c1 * b2 - g * b1) + lam * α * (g * (a1 - 1) - c1 * (a2 - 1)))
    (W126 : β * ((1 - c1) * b2 + (g - 1) * b1) < lam * α * ((1 - c1) * a2 + (g - 1) * a1)) :
    0 < β * (c1 * b2 + g - c1 - g * b1) + lam * α * (g * a1 - c1 * a2) := by
  have h : 0 < (a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2) *
      (β * (c1 * b2 + g - c1 - g * b1) + lam * α * (g * a1 - c1 * a2)) := by
    linarith only [mul_pos hF71 W012, mul_pos hF03 (sub_pos.2 W126), hF71, W012, hF03, W126]
  exact (pos_iff_pos_of_mul_pos h).1 hF06

private theorem k0ws_depth_hi (a1 b1 a2 b2 lam : ℝ) (hl : 1 < lam) (hbb : b1 < b2) (hab : a1 + b1 < a2 + b2)
    (hD : a2 + lam * b2 ≠ lam) :
    (a2 + lam * b2 < lam ∧ (a1 + lam * b1 < 1 ∨ a1 + lam * b1 < a2 + lam * b2)) ∨
      (lam < a2 + lam * b2 ∧ a1 + lam * b1 < a2 + lam * b2) := by
  have h : a1 + lam * b1 < a2 + lam * b2 := by linarith only [mul_pos (sub_pos.2 hl) (sub_pos.2 hbb), hab, hl, hbb]
  rcases lt_or_gt_of_ne hD with h1 | h1
  · exact Or.inl ⟨h1, Or.inr h⟩
  · exact Or.inr ⟨h1, h⟩

private theorem k0ws_window (a1 b1 c1 a2 b2 g p q : ℝ) (ha1 : 1 ≤ a1) (hc1 : 0 < c1)
    (ha2 : 0 < a2) (hg : 1 < g) (hp : 0 < p) (hq : 1 < q)
    (hF04 : 0 < b2 * c1 - b1 * g) (hF06 : 0 < a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2)
    (hF13 : 0 < a1 + b1 + c1 - 1) (hF71 : 0 < a1 * b2 + a1 * g - a1 - a2 * b1 - a2 * c1 + a2)
    (hF66 : 0 < -a2 * q + a2 + b2 * p + g * p - p) (hfar : c1 < g)
    (hy126 : 0 < (1 - c1) * a2 + (g - 1) * a1)
    (hP : 0 ≤ g * (a1 - 1) - c1 * (a2 - 1) ∨
      -a1 * g * q + a2 * c1 * q + b1 * g * p - b1 * g - b2 * c1 * p + b2 * c1 - c1 * q + g * q <
        -a1 * g + a2 * c1 - b1 * g + b2 * c1 - c1 + g) :
    ∃ lo hi : ℝ, 0 ≤ lo ∧ lo < hi ∧ ∀ ν : ℝ, lo < ν → ν < hi →
      b1 < ν * (a1 + c1 - 1) ∧
      (1 - c1) * b2 + (g - 1) * b1 < ν * ((1 - c1) * a2 + (g - 1) * a1) ∧
      ν * a2 < b2 + g - 1 ∧ q - 1 < ν * p ∧
      0 < (c1 * b2 - g * b1) + ν * (g * (a1 - 1) - c1 * (a2 - 1)) := by
  have hy016 : 0 < a1 + c1 - 1 := by linarith
  obtain ⟨lo, hlo⟩ : ∃ lo : ℝ, lo = max (max (b1 / (a1 + c1 - 1))
      (((1 - c1) * b2 + (g - 1) * b1) / ((1 - c1) * a2 + (g - 1) * a1))) ((q - 1) / p) := ⟨_, rfl⟩
  have hl1 : b1 / (a1 + c1 - 1) ≤ lo := by
    rw [hlo]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hl2 : ((1 - c1) * b2 + (g - 1) * b1) / ((1 - c1) * a2 + (g - 1) * a1) ≤ lo := by
    rw [hlo]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hl3 : (q - 1) / p ≤ lo := by rw [hlo]; exact le_max_right _ _
  have hl0 : 0 < lo := lt_of_lt_of_le (div_pos (by linarith) hp) hl3
  have hlt1 : lo < (b2 + g - 1) / a2 := by
    rw [hlo]
    refine max_lt (max_lt ?_ ?_) ?_
    · rw [div_lt_div_iff₀ hy016 ha2]
      linarith only [mul_pos (sub_pos.2 hg) hF13, hF06, hg, hF13]
    · rw [div_lt_div_iff₀ hy126 ha2]
      linarith only [mul_pos (sub_pos.2 hg) hF71, hg, hF71]
    · rw [div_lt_div_iff₀ hp ha2]
      linarith only [hF66]
  have common : ∀ ν : ℝ, lo < ν → ν < (b2 + g - 1) / a2 →
      b1 < ν * (a1 + c1 - 1) ∧
      (1 - c1) * b2 + (g - 1) * b1 < ν * ((1 - c1) * a2 + (g - 1) * a1) ∧
      ν * a2 < b2 + g - 1 ∧ q - 1 < ν * p := by
    intro ν h1 h2
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (div_lt_iff₀ hy016).1 (lt_of_le_of_lt hl1 h1)
    · exact (div_lt_iff₀ hy126).1 (lt_of_le_of_lt hl2 h1)
    · exact (lt_div_iff₀ ha2).1 h2
    · exact (div_lt_iff₀ hp).1 (lt_of_le_of_lt hl3 h1)
  by_cases hy : g * (a1 - 1) - c1 * (a2 - 1) < 0
  · have hP' : -a1 * g * q + a2 * c1 * q + b1 * g * p - b1 * g - b2 * c1 * p + b2 * c1 - c1 * q + g * q <
        -a1 * g + a2 * c1 - b1 * g + b2 * c1 - c1 + g := by
      rcases hP with h | h
      · exact absurd h (not_le.2 hy)
      · exact h
    have hny : 0 < -(g * (a1 - 1) - c1 * (a2 - 1)) := neg_pos.2 hy
    have hlt2 : lo < (b2 * c1 - b1 * g) / (-(g * (a1 - 1) - c1 * (a2 - 1))) := by
      rw [hlo]
      refine max_lt (max_lt ?_ ?_) ?_
      · rw [div_lt_div_iff₀ hy016 hny]
        linarith only [mul_pos hc1 hF06, hc1, hF06]
      · rw [div_lt_div_iff₀ hy126 hny]
        linarith only [mul_pos (sub_pos.2 hfar) hF06, hfar, hF06]
      · rw [div_lt_div_iff₀ hp hny]
        linarith only [hP']
    refine ⟨lo, min ((b2 + g - 1) / a2) ((b2 * c1 - b1 * g) / (-(g * (a1 - 1) - c1 * (a2 - 1)))),
      hl0.le, lt_min hlt1 hlt2, ?_⟩
    intro ν h1 h2
    obtain ⟨w1, w2, w3, w4⟩ := common ν h1 (lt_of_lt_of_le h2 (min_le_left _ _))
    refine ⟨w1, w2, w3, w4, ?_⟩
    have := (lt_div_iff₀ hny).1 (lt_of_lt_of_le h2 (min_le_right _ _))
    linarith
  · push Not at hy
    refine ⟨lo, (b2 + g - 1) / a2, hl0.le, hlt1, ?_⟩
    intro ν h1 h2
    obtain ⟨w1, w2, w3, w4⟩ := common ν h1 h2
    refine ⟨w1, w2, w3, w4, ?_⟩
    have hν : 0 < ν := lt_trans hl0 h1
    linarith only [mul_nonneg hν.le hy, hF04, hν, hy]

private theorem k0ws_toW (α β lam : ℝ) (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam)
    (a1 b1 c1 a2 b2 g p q : ℝ) (hp1 : p ≤ 1) (hq : 1 < q)
    (hF06 : 0 < a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2)
    (hF71 : 0 < a1 * b2 + a1 * g - a1 - a2 * b1 - a2 * c1 + a2)
    (hF03 : 0 < -a1 * g + a2 * c1 - b1 * g + b2 * c1 - c1 + g)
    (h016 : b1 < (lam * α / β) * (a1 + c1 - 1))
    (h126 : (1 - c1) * b2 + (g - 1) * b1 < (lam * α / β) * ((1 - c1) * a2 + (g - 1) * a1))
    (h7 : (lam * α / β) * a2 < b2 + g - 1) (h5a : q - 1 < (lam * α / β) * p)
    (h012 : 0 < (c1 * b2 - g * b1) + (lam * α / β) * (g * (a1 - 1) - c1 * (a2 - 1))) :
    β * b1 < lam * α * (a1 + c1 - 1) ∧
    β * ((1 - c1) * b2 + (g - 1) * b1) < lam * α * ((1 - c1) * a2 + (g - 1) * a1) ∧
    lam * α * a2 < β * (b2 + g - 1) ∧ β * (q - 1) < lam * α * p ∧
    lam * α * (p - 1) < β * q ∧
    0 < β * (c1 * b2 - g * b1) + lam * α * (g * (a1 - 1) - c1 * (a2 - 1)) ∧
    0 < β * (c1 * b2 + g - c1 - g * b1) + lam * α * (g * a1 - c1 * a2) := by
  have e0 : β * (lam * α / β) = lam * α := by field_simp
  have e : ∀ Y : ℝ, β * ((lam * α / β) * Y) = lam * α * Y := by
    intro Y; calc β * ((lam * α / β) * Y) = (β * (lam * α / β)) * Y := by ring
      _ = lam * α * Y := by rw [e0]
  have W016 := mul_lt_mul_of_pos_left h016 hβ
  have W126 := mul_lt_mul_of_pos_left h126 hβ
  have W7 := mul_lt_mul_of_pos_left h7 hβ
  have W5a := mul_lt_mul_of_pos_left h5a hβ
  have W012 := mul_pos hβ h012
  rw [e] at W016 W126 W7 W5a
  rw [mul_add, e] at W012
  have W126' : β * ((1 - c1) * b2 + (g - 1) * b1) < lam * α * ((1 - c1) * a2 + (g - 1) * a1) := W126
  refine ⟨W016, W126', W7, W5a, ?_, W012, k0ws_W123 α β lam a1 b1 c1 a2 b2 g hF06 hF71 hF03 W012 W126'⟩
  have : lam * α * (p - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [hp1])
  linarith only [mul_pos hβ (by linarith : (0:ℝ) < q), hq, this, hβ]

private theorem k0ws_choose (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (a1 b1 c1 a2 b2 g p q : ℝ) (ha1 : 1 ≤ a1) (hb1 : 0 < b1) (hc1 : 0 < c1) (ha2 : 0 < a2)
    (hb2 : 0 < b2) (hg : 1 < g) (hp : 0 < p) (hp1 : p ≤ 1) (hq : 1 < q)
    (hF04 : 0 < b2 * c1 - b1 * g) (hF06 : 0 < a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2)
    (hF03 : 0 < -a1 * g + a2 * c1 - b1 * g + b2 * c1 - c1 + g) (hF13 : 0 < a1 + b1 + c1 - 1)
    (hF71 : 0 < a1 * b2 + a1 * g - a1 - a2 * b1 - a2 * c1 + a2)
    (hF66 : 0 < -a2 * q + a2 + b2 * p + g * p - p) (hfar : c1 < g) (hbb : b1 < b2)
    (hy126 : 0 < (1 - c1) * a2 + (g - 1) * a1) (hab : a1 + b1 < a2 + b2)
    (hP : 0 ≤ g * (a1 - 1) - c1 * (a2 - 1) ∨
      -a1 * g * q + a2 * c1 * q + b1 * g * p - b1 * g - b2 * c1 * p + b2 * c1 - c1 * q + g * q <
        -a1 * g + a2 * c1 - b1 * g + b2 * c1 - c1 + g) :
    ∃ lam : ℝ, 0 < lam ∧
      β * b1 < lam * α * (a1 + c1 - 1) ∧
      β * ((1 - c1) * b2 + (g - 1) * b1) < lam * α * ((1 - c1) * a2 + (g - 1) * a1) ∧
      lam * α * a2 < β * (b2 + g - 1) ∧ β * (q - 1) < lam * α * p ∧
      lam * α * (p - 1) < β * q ∧
      0 < β * (c1 * b2 - g * b1) + lam * α * (g * (a1 - 1) - c1 * (a2 - 1)) ∧
      0 < β * (c1 * b2 + g - c1 - g * b1) + lam * α * (g * a1 - c1 * a2) ∧
      ((lam < 1 ∧ 1 < a1 + lam * b1 ∧ a2 + lam * b2 ≠ a1 + lam * b1 ∧ a2 + lam * b2 ≠ 1 ∧
          a2 + lam * b2 ≠ lam) ∨
       (1 < lam ∧ a1 + lam * b1 ≠ 1 ∧ a1 + lam * b1 ≠ lam ∧ a2 + lam * b2 ≠ a1 + lam * b1 ∧
          a2 + lam * b2 ≠ 1 ∧ a2 + lam * b2 ≠ lam ∧
          ((a2 + lam * b2 < lam ∧ (a1 + lam * b1 < 1 ∨ a1 + lam * b1 < a2 + lam * b2)) ∨
            (lam < a2 + lam * b2 ∧ a1 + lam * b1 < a2 + lam * b2)))) := by
  obtain ⟨lo, hi, hlo0, hlohi, hW⟩ := k0ws_window a1 b1 c1 a2 b2 g p q ha1 hc1 ha2 hg hp hq hF04
    hF06 hF13 hF71 hF66 hfar hy126 hP
  have hνl : ∀ (lam : ℝ) (L : ℝ), L * β / α < lam → L < lam * α / β := by
    intro lam L h
    rw [lt_div_iff₀ hβ]; have := (div_lt_iff₀ hα).1 h; linarith
  have hνh : ∀ (lam : ℝ) (H : ℝ), lam < H * β / α → lam * α / β < H := by
    intro lam H h
    rw [div_lt_iff₀ hβ]; have := (lt_div_iff₀ hα).1 h; linarith
  have hint : ∀ L H : ℝ, L < H → L * β / α < H * β / α := by
    intro L H h
    rw [div_lt_div_iff₀ hα hα]; linarith only [mul_pos (sub_pos.2 h) (mul_pos hβ hα), h, hβ, hα]
  by_cases hr : lo < α / β
  · obtain ⟨lam, hl1, hl2, t1, t2, t3⟩ := k0fc4_avoid3 (lo * β / α) (min hi (α / β) * β / α)
      (hint _ _ (lt_min hlohi hr)) (a2 - a1) (b2 - b1) (a2 - 1) b2 a2 (b2 - 1)
      (Or.inr (sub_ne_zero.2 hbb.ne')) (Or.inr hb2.ne') (Or.inl ha2.ne')
    have hν1 := hνl lam lo hl1
    have hν2 := hνh lam _ hl2
    have hlam : 0 < lam :=
      lt_of_le_of_lt (div_nonneg (mul_nonneg hlo0 hβ.le) hα.le) hl1
    obtain ⟨w1, w2, w3, w4, w5⟩ := hW (lam * α / β) hν1 (lt_of_lt_of_le hν2 (min_le_left _ _))
    obtain ⟨W016, W126, W7, W5a, W5b, W012, W123⟩ := k0ws_toW α β lam hα hβ hlam a1 b1 c1 a2 b2 g
      p q hp1 hq hF06 hF71 hF03 w1 w2 w3 w4 w5
    have hl1' : lam < 1 := by
      have h := lt_of_lt_of_le hν2 (min_le_right _ _)
      have h' := (div_lt_div_iff₀ hβ hβ).1 h
      by_contra hc; push Not at hc
      nlinarith only [mul_pos hα hβ, h', hc, hα, hβ]
    refine ⟨lam, hlam, W016, W126, W7, W5a, W5b, W012, W123, Or.inl ⟨hl1', ?_, ?_, ?_, ?_⟩⟩
    · linarith only [mul_pos hlam hb1, ha1, hlam, hb1]
    · intro h; apply t1; linarith only [h]
    · intro h; apply t2; linarith only [h]
    · intro h; apply t3; linarith only [h]
  · push Not at hr
    obtain ⟨lam, hl1, hl2, t1, t2, t3⟩ := k0fc4_avoid3 (lo * β / α) (hi * β / α)
      (hint _ _ hlohi) a1 (b1 - 1) a2 (b2 - 1) 1 0
      (Or.inl (by linarith : a1 ≠ 0)) (Or.inl ha2.ne') (Or.inl one_ne_zero)
    have hν1 := hνl lam lo hl1
    have hν2 := hνh lam _ hl2
    have hl1' : 1 < lam := by
      have h1 := (div_le_iff₀ hβ).1 hr
      have h2 := (div_lt_iff₀ hα).1 hl1
      by_contra hc; push Not at hc
      nlinarith only [h1, h2, hα, hc]
    have hlam : 0 < lam := by linarith
    obtain ⟨w1, w2, w3, w4, w5⟩ := hW (lam * α / β) hν1 hν2
    obtain ⟨W016, W126, W7, W5a, W5b, W012, W123⟩ := k0ws_toW α β lam hα hβ hlam a1 b1 c1 a2 b2 g
      p q hp1 hq hF06 hF71 hF03 w1 w2 w3 w4 w5
    have hD2c : a2 + lam * b2 ≠ lam := by intro h; apply t2; linarith only [h]
    refine ⟨lam, hlam, W016, W126, W7, W5a, W5b, W012, W123, Or.inr ⟨hl1', ?_, ?_, ?_, ?_, hD2c,
      k0ws_depth_hi a1 b1 a2 b2 lam hl1' hbb hab hD2c⟩⟩
    · exact (by have := mul_pos hlam hb1; linarith : 1 < a1 + lam * b1).ne'
    · intro h; apply t1; linarith only [h]
    · exact (by have := mul_pos (sub_pos.2 hl1') (sub_pos.2 hbb); linarith : a1 + lam * b1 < a2 + lam * b2).ne'
    · exact (by have := mul_pos (sub_pos.2 hl1') hb2; linarith : 1 < a2 + lam * b2).ne'

theorem k0G1_window_sub {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht : 0 < t) (ht1 : t < 1) (hs1 : s ≤ 1)
    (h4 : 1 ≤ oblX0 x 4) (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (ha1 : 1 ≤ a1) (hg : 1 < g)
    (hP6 : oblX6 x 3 ≤ oblX6 x 4 ∨ oblX6 x 5 < oblX6 x 3) : Gen.AnyFaceChord F := by
  obtain ⟨hα, hβ, hD⟩ := k0fc_frame_facts F h3
  obtain ⟨hF04, hF06, hF03, hF13, hF54, hF71, hF66⟩ := k0ws_fac F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨hq1, hp1, hpq⟩ := k0ws_pq h3 hα hβ hx5 hdec hs ht ht1 hs1
  obtain ⟨v4, v3, v4', v5⟩ := k0ws_obl_vals hD a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  have hb1 := k0fc_coefB F 1 a1 b1 c1 hx1 (by decide)
  have hb2 := k0fc_coefB F 2 a2 b2 g hx2 (by decide)
  have ha2 := k0fc_coefA F 2 a2 b2 g hx2 (by decide)
  have hc1 := k0fc_coefC F 1 a1 b1 c1 hx1 (by decide)
  have hx5' : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    rw [hx5]; simp
  have hp := k0fc_coefA F 5 p q 0 hx5' (by decide)
  have hA4 := k0ws_a4 a1 b1 c1 a2 b2 g hF06 (by rw [← v4]; exact h4)
  obtain ⟨hfar, hbb, hy126, hab⟩ := k0ws_facts a1 b1 c1 a2 b2 g ha1 hb1 hc1 ha2 hg hF04 hF03
    hF13 hF54 hA4
  have hP : 0 ≤ g * (a1 - 1) - c1 * (a2 - 1) ∨
      -a1 * g * q + a2 * c1 * q + b1 * g * p - b1 * g - b2 * c1 * p + b2 * c1 - c1 * q + g * q <
        -a1 * g + a2 * c1 - b1 * g + b2 * c1 - c1 + g := by
    rcases hP6 with h | h
    · rw [v3, v4', div_le_div_iff_of_pos_right hF06] at h
      left; linarith only [h]
    · rw [v5, v3, div_lt_div_iff_of_pos_right hF06] at h
      right; exact h
  obtain ⟨lam, hlam, W016, W126, W7, W5a, W5b, W012, W123, hcase⟩ :=
    k0ws_choose ⟪x 0 - x 4, x 0 - x 4⟫ ⟪x 3 - x 4, x 3 - x 4⟫ hα hβ a1 b1 c1 a2 b2 g p q ha1 hb1 hc1
      ha2 hb2 hg hp hp1 hq1 hF04 hF06 hF03 hF13 hF71 hF66 hfar hbb hy126 hab hP
  have hoff : a2 + b2 ≠ 1 := by intro h; linarith
  rcases hcase with ⟨hl1, hD1, hD2a, hD2b, hD2c⟩ | ⟨hl1, hD1a, hD1b, hD2a, hD2b, hD2c, hU⟩
  · exact k0fcG1_R1lam F h3 lam hlam hl1 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hpq hfar hD1 hD2a hD2b
      hD2c hoff W016 W126 W7 W5a W5b W012 W123
  · exact k0fcG1_R1lam_hi F h3 lam hl1 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hpq hfar hD1a hD1b hD2a
      hD2b hD2c hU hoff W016 W126 W7 W5a W5b W012 W123

end Minimality.T24.K0fc
