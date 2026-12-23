module

public import Minimality.Type24OffOB1K0R4Window
public import Minimality.Type24OffOB1K0G1Tie
public import Minimality.Type24OffOB1K0VmAC
public import Minimality.Type24OffOB1K0PR

/-!
# Type24OffOB1K0R4Split

K0 R4 split for b2 > 1 and the S fact a1 < 1: k0_c4_gt1_of_DK0, k0R4_a1_lt1_S, k0R4_window_S' (k0R4_window_S without hc4), k0R4_g_ge1, k0vb_f0_sep, k0R4_pd1_facets, k0R4_h7, k0R4_a4_gt1, k0R4_D1a, k0R4_D1b, k0R4_split_b2 (R4 frame, s <= 1, b2 > 1, not CornA, not OB1 -> LexAny; hne only needed when vmAl < 1).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.OSpec Minimality.T24.K0fc

namespace Minimality.T24.K0fc

variable {x : Fin 7 → ℝ³}

/-! ### Part 1: S facts -/

/-! ### Part 2: sign lemmas -/

private theorem k0R4_cornA (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x) (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (hc1 : c1 < 1) (hg : g < 1) (hb2 : 1 < b2) : K0CornA x := by
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨hα, hβ, -⟩ := k0fc_frame_facts F h3
  have hγ : 0 < ⟪x 6 - x 4, x 6 - x 4⟫ := (vm_ABC_pos F).2.2
  have I := k0vb_inner_all h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi4 hi6 hi3
    rw [(I i).1]
    exact mul_pos (k0vb_cA_pos pa1 pa2 pp i hi4 hi6 hi3) hα
  · intro i
    rw [(I i).2.2, (I i).2.1]
    exact ⟨mul_nonneg (k0vb_cC_nn pc1.le pg.le i) hγ.le, mul_nonneg (k0vb_cB_nn pb1.le pb2.le pq.le i) hβ.le⟩
  · intro i hi
    rw [(I i).2.2]
    have := k0vb_cC_lt hc1 hg i hi
    nlinarith only [hγ, this]
  · refine ⟨2, ?_⟩
    rw [(I 2).2.1]
    have : k0fc_cB b1 b2 q 2 = b2 := by simp [k0fc_cB]
    rw [this]; nlinarith only [hb2, hβ]

theorem k0R4_g_ge1 (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x) (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (hb2 : 1 < b2) (hc1 : c1 < 1) (hA : ¬ K0CornA x) : 1 ≤ g := by
  by_contra hg; push Not at hg
  exact hA (k0R4_cornA F h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hc1 hg hb2)

theorem k0vb_f0_sep (F : S0xFac 9 s0x_S24 x) (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (ha1 : a1 < 1) (ha12 : a1 < a2) (hb : b1 < b2) (hc : c1 < g) :
    0 < ⟪F.N 0, x 6 - x 4⟫ ∧ ⟪F.N 0, k0vb_w x⟫ < 0 := by
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  have L1 := k0fc_f_lin F 0 1 a1 b1 c1 hx1
  have L2 := k0fc_f_lin F 0 2 a2 b2 g hx2
  rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide)] at L1
  rw [F.zero 0 2 (by decide), F.zero 0 0 (by decide)] at L2
  have n4 := F.neg 0 4 (by decide)
  have hX : 0 < b2 * (1 - a1) + b1 * (a2 - 1) := by
    linarith only [mul_pos (sub_pos.2 hb) (sub_pos.2 ha1), mul_pos pb1 (sub_pos.2 ha12), hb, ha1,
      pb1, ha12]
  have hY : 0 ≤ g * (1 - a1) + c1 * (a2 - 1) := by
    linarith only [mul_pos (sub_pos.2 hc) (sub_pos.2 ha1), mul_pos pc1 (sub_pos.2 ha12), hc, ha1,
      pc1, ha12]
  have hF06 := (k0ws_fac F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5).2.2.2.2.2.2
  have hF04 := (k0ws_fac F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5).1
  have e6 : (b2 * c1 - b1 * g) * (F.f 0 (x 6) - F.f 0 (x 4)) =
      (-F.f 0 (x 4)) * (b2 * (1 - a1) + b1 * (a2 - 1)) := by
    linear_combination (-b2) * L1 + b1 * L2
  have e3 : (b2 * c1 - b1 * g) * (F.f 0 (x 3) - F.f 0 (x 4)) =
      F.f 0 (x 4) * (g * (1 - a1) + c1 * (a2 - 1)) := by
    linear_combination g * L1 - c1 * L2
  refine ⟨?_, ?_⟩
  · rw [k0vb_E]
    by_contra hE; push Not at hE
    linarith only [mul_pos (neg_pos.2 n4) hX, mul_nonneg hF04.le (neg_nonneg.2 hE), e6, n4, hX,
      hF04, hE]
  · rw [k0vb_W]
    by_contra hG; push Not at hG
    nlinarith only [mul_neg_of_neg_of_pos n4 (by linarith : (0 : ℝ) < 2 * (g * (1 - a1) + c1 * (a2 - 1)) + (b2 * (1 - a1) + b1 * (a2 - 1))),
      mul_nonneg hF04.le hG, hX, hY, e6, e3, n4, hF04, hG]

theorem k0R4_pd1_facets (F : S0xFac 9 s0x_S24 x) (a1 b1 c1 a2 b2 g p q mu : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (ha2 : a2 = mu * p) (hb2 : b2 = mu * q)
    (hmu1 : 1 ≤ mu) (hp1 : p ≤ 1) (hq1 : q < 1) (hc1 : c1 < 1) :
    F.f 2 (x 6) < F.f 2 (x 1) ∧ F.f 3 (x 6) < F.f 3 (x 1) ∧ F.f 6 (x 6) < F.f 6 (x 1) := by
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  have hx5' : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    rw [hx5]; simp
  subst ha2 hb2
  refine ⟨?_, ?_, ?_⟩
  · have K1 := k0fc_f_lin F 2 1 a1 b1 c1 hx1
    have K2 := k0fc_f_lin F 2 2 (mu * p) (mu * q) g hx2
    have K5 := k0fc_f_lin F 2 5 p q 0 hx5'
    rw [F.zero 2 0 (by decide)] at K1
    rw [F.zero 2 2 (by decide), F.zero 2 0 (by decide)] at K2
    rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide)] at K5
    have n4 := F.neg 2 4 (by decide)
    have G : g * q * (F.f 2 (x 6) - F.f 2 (x 1)) =
        (g * (a1 * q + b1 * (1 - p)) + q * (mu - 1) * (1 - c1)) * F.f 2 (x 4) := by
      linear_combination (-(g * q)) * K1 + (-((1 - c1) * q)) * K2 + ((1 - c1) * mu * q + g * b1) * K5
    have hS : 0 < g * (a1 * q + b1 * (1 - p)) + q * (mu - 1) * (1 - c1) := by
      linarith only [mul_pos (mul_pos pg pa1) pq,
        mul_nonneg (mul_nonneg pg.le pb1.le) (sub_nonneg.2 hp1),
        mul_nonneg (mul_nonneg pq.le (sub_nonneg.2 hmu1)) (sub_pos.2 hc1).le, pg, pa1, pq, pb1, hp1,
        hmu1, hc1]
    by_contra h; push Not at h
    linarith only [mul_nonneg (mul_pos pg pq).le (sub_nonneg.2 h), mul_pos hS (neg_pos.2 n4), G,
      pg, pq, h, hS, n4]
  · have K1 := k0fc_f_lin F 3 1 a1 b1 c1 hx1
    rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide), F.zero 3 3 (by decide)] at K1
    have n6 := F.neg 3 6 (by decide)
    linarith only [mul_pos (sub_pos.2 hc1) (neg_pos.2 n6), K1, hc1, n6]
  · have K1 := k0fc_f_lin F 6 1 a1 b1 c1 hx1
    have K2 := k0fc_f_lin F 6 2 (mu * p) (mu * q) g hx2
    have K5 := k0fc_f_lin F 6 5 p q 0 hx5'
    rw [F.zero 6 3 (by decide)] at K1
    rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide)] at K2
    rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide)] at K5
    have n4 := F.neg 6 4 (by decide)
    have G : g * p * (F.f 6 (x 6) - F.f 6 (x 1)) =
        (a1 * g * (1 - q) + b1 * g * p + p * (mu - 1) * (1 - c1)) * F.f 6 (x 4) := by
      linear_combination (-(g * p)) * K1 + (-((1 - c1) * p)) * K2 + ((1 - c1) * mu * p + g * a1) * K5
    have hS : 0 < a1 * g * (1 - q) + b1 * g * p + p * (mu - 1) * (1 - c1) := by
      linarith only [mul_pos (mul_pos pa1 pg) (sub_pos.2 hq1), mul_pos (mul_pos pb1 pg) pp,
        mul_nonneg (mul_nonneg pp.le (sub_nonneg.2 hmu1)) (sub_pos.2 hc1).le, pa1, pg, hq1, pb1, pp,
        hmu1, hc1]
    by_contra h; push Not at h
    linarith only [mul_nonneg (mul_pos pg pp).le (sub_nonneg.2 h), mul_pos hS (neg_pos.2 n4), G,
      pg, pp, h, hS, n4]

theorem k0R4_h7 (F : S0xFac 9 s0x_S24 x) (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4)) (h : 1 < b2 + g) :
    F.f 7 (x 0) < F.f 7 (x 4) := by
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  have K2 := k0fc_f_lin F 7 2 a2 b2 g hx2
  rw [F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at K2
  have n4 := F.neg 7 4 (by decide)
  by_contra hh; push Not at hh
  linarith only [mul_nonneg pa2.le (sub_nonneg.2 hh), mul_pos (sub_pos.2 h) (neg_pos.2 n4), K2,
    pa2, hh, h, n4]

theorem k0R4_a4_gt1 (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x) (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (hg : 1 ≤ g) (hc1 : c1 < 1) : 1 < oblX0 x 4 := by
  obtain ⟨-, -, hD⟩ := k0fc_frame_facts F h3
  obtain ⟨-, hF06, -⟩ := k0ws_fac F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨v4, -, -, -⟩ := k0ws_obl_vals hD a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  rw [v4, one_lt_div hF06]
  linarith only [mul_pos pb2 (sub_pos.2 hc1), mul_nonneg pb1.le (sub_nonneg.2 hg), pb2, hc1, pb1,
    hg]

private theorem k0r4x_G (h3 : K0Orth3 x) (a1 b1 c1 a2 b2 g : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4)) :
    ⟪x 0 - x 1, x 2 - x 1⟫ = vmA x * ((1 - a1) * (a2 - a1)) + vmB x * ((-b1) * (b2 - b1)) +
        vmC x * ((-c1) * (g - c1)) ∧
    ⟪x 0 - x 1, x 6 - x 1⟫ = vmA x * ((1 - a1) * (-a1)) + vmB x * ((-b1) * (-b1)) +
        vmC x * ((-c1) * (1 - c1)) ∧
    ⟪x 2 - x 1, x 6 - x 1⟫ = vmA x * ((a2 - a1) * (-a1)) + vmB x * ((b2 - b1) * (-b1)) +
        vmC x * ((g - c1) * (1 - c1)) ∧
    ⟪x 3 - x 2, x 1 - x 6⟫ = vmA x * ((-a2) * a1) + vmB x * ((1 - b2) * b1) +
        vmC x * ((-g) * (c1 - 1)) := by
  obtain ⟨h03, h06, h36⟩ := h3
  have h30 : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h03
  have h60 : ⟪x 6 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h06
  have h63 : ⟪x 6 - x 4, x 3 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h36
  have v0 : x 0 - x 1 = (1 - a1) • (x 0 - x 4) + (-b1) • (x 3 - x 4) + (-c1) • (x 6 - x 4) := by
    rw [show x 0 - x 1 = (x 0 - x 4) - (x 1 - x 4) by abel, hx1]; module
  have v2 : x 2 - x 1 = (a2 - a1) • (x 0 - x 4) + (b2 - b1) • (x 3 - x 4) + (g - c1) • (x 6 - x 4) := by
    rw [show x 2 - x 1 = (x 2 - x 4) - (x 1 - x 4) by abel, hx2, hx1]; module
  have v6 : x 6 - x 1 = (-a1) • (x 0 - x 4) + (-b1) • (x 3 - x 4) + (1 - c1) • (x 6 - x 4) := by
    rw [show x 6 - x 1 = (x 6 - x 4) - (x 1 - x 4) by abel, hx1]; module
  have v32 : x 3 - x 2 = (-a2) • (x 0 - x 4) + (1 - b2) • (x 3 - x 4) + (-g) • (x 6 - x 4) := by
    rw [show x 3 - x 2 = (x 3 - x 4) - (x 2 - x 4) by abel, hx2]; module
  have v16 : x 1 - x 6 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + (c1 - 1) • (x 6 - x 4) := by
    rw [show x 1 - x 6 = (x 1 - x 4) - (x 6 - x 4) by abel, hx1]; module
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [v0, v2]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h03, h06, h30, h36, h60, h63]
    unfold vmA vmB vmC; ring
  · rw [v0, v6]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h03, h06, h30, h36, h60, h63]
    unfold vmA vmB vmC; ring
  · rw [v2, v6]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h03, h06, h30, h36, h60, h63]
    unfold vmA vmB vmC; ring
  · rw [v32, v16]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h03, h06, h30, h36, h60, h63]
    unfold vmA vmB vmC; ring

theorem k0R4_D1a (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x) (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (hO : ¬ H24K.SAT.OB1 x) (hb : b1 < b2) (hc : c1 < g) (h : 1 ≤ a1 ∨ a2 ≤ a1) :
    0 < ⟪x 0 - x 1, x 6 - x 1⟫ ∨ 0 < ⟪x 2 - x 1, x 6 - x 1⟫ := by
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨e02, e06, e26, -⟩ := k0r4x_G h3 a1 b1 c1 a2 b2 g hx1 hx2
  have hO' : 0 < ⟪x 0 - x 1, x 2 - x 1⟫ ∨ 0 < ⟪x 0 - x 1, x 6 - x 1⟫ ∨ 0 < ⟪x 2 - x 1, x 6 - x 1⟫ := by
    unfold H24K.SAT.OB1 at hO
    simp only [not_and_or, not_le] at hO
    exact hO
  have hBb : 0 < vmB x * (b2 - b1) * b1 := mul_pos (mul_pos hB (sub_pos.2 hb)) pb1
  have hCc : 0 < vmC x * (g - c1) * c1 := mul_pos (mul_pos hC (sub_pos.2 hc)) pc1
  by_cases ha : a2 ≤ a1
  · have hlt : ⟪x 0 - x 1, x 2 - x 1⟫ < ⟪x 2 - x 1, x 6 - x 1⟫ := by
      rw [e02, e26]
      linarith only [mul_nonneg hA.le (sub_nonneg.2 ha), mul_pos hC (sub_pos.2 hc), hA, ha, hC, hc]
    rcases hO' with h' | h' | h'
    · right; linarith
    · left; exact h'
    · right; exact h'
  · push Not at ha
    have ha1 : 1 ≤ a1 := h.resolve_right (not_le.2 ha)
    have hneg : ⟪x 0 - x 1, x 2 - x 1⟫ < 0 := by
      rw [e02]
      linarith only [mul_nonneg hA.le (mul_nonneg (sub_nonneg.2 ha1) (sub_pos.2 ha).le), hBb, hCc,
        hA, ha1, ha]
    rcases hO' with h' | h' | h'
    · linarith
    · left; exact h'
    · right; exact h'

theorem k0R4_D1b (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x) (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (hb2 : 1 ≤ b2) (hg : 1 ≤ g) (hc1 : c1 < 1) (hAl : vmAl x = a2) (hGa : vmGa x = g)
    (hreg : ¬ (vmAl x / vmGa x < vmC x / vmA x * (1 - 1 / oblX0 x 4))) :
    ⟪x 3, x 1 - x 6⟫ < ⟪x 2, x 1 - x 6⟫ := by
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨-, -, hDet⟩ := k0fc_frame_facts F h3
  obtain ⟨-, hF06, -, hF13, -⟩ := k0ws_fac F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨-, -, -, e32⟩ := k0r4x_G h3 a1 b1 c1 a2 b2 g hx1 hx2
  obtain ⟨v4, -, -, -⟩ := k0ws_obl_vals hDet a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  have ha4 := k0R4_a4_gt1 F h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hg hc1
  obtain ⟨a4, ha4e⟩ : ∃ a4, a4 = oblX0 x 4 := ⟨_, rfl⟩
  rw [← ha4e] at ha4 hreg
  have ha4F : a4 * (a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2) = a1 * b2 - a2 * b1 := by
    rw [ha4e, v4]; field_simp
  have hS1 : 0 < a1 + c1 - 1 := by
    have : b2 * (a1 + c1 - 1) = (a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2) + b1 * (a2 + g - 1) := by ring
    by_contra h; push Not at h
    linarith only [mul_nonneg pb2.le (neg_nonneg.2 h),
      mul_nonneg pb1.le (by linarith : (0 : ℝ) ≤ a2 + g - 1), hg, pa2, hF06, pb2, h, pb1]
  have hK : 0 < a4 * (a1 + c1 - 1) - a1 := by
    have hid : (a4 * (a1 + c1 - 1) - a1) * (a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2) =
        b1 * ((g - 1) * (a1 + c1 - 1) + (1 - c1) * (a2 + g - 1)) := by
      linear_combination (a1 + c1 - 1) * ha4F
    have hpos : 0 < b1 * ((g - 1) * (a1 + c1 - 1) + (1 - c1) * (a2 + g - 1)) := by
      refine mul_pos pb1 ?_
      linarith only [mul_nonneg (sub_nonneg.2 hg) hS1.le, mul_pos (sub_pos.2 hc1) pa2,
        mul_nonneg (sub_pos.2 hc1).le (sub_nonneg.2 hg), hg, hS1, hc1, pa2]
    rw [← hid] at hpos
    exact (pos_iff_pos_of_mul_pos hpos).2 hF06
  have hreg' := not_lt.1 hreg
  rw [hAl, hGa] at hreg'
  have e : vmC x / vmA x * (1 - 1 / a4) = vmC x * (a4 - 1) / (vmA x * a4) := by
    have : a4 ≠ 0 := by linarith
    field_simp
  rw [e, div_le_div_iff₀ (mul_pos hA (by linarith)) pg] at hreg'
  have hkey : (a4 - 1) * ⟪x 3 - x 2, x 1 - x 6⟫ =
      -(vmA x * a2 * (a4 * (a1 + c1 - 1) - a1)) + (a4 - 1) * vmB x * b1 * (1 - b2) +
        (1 - c1) * (vmC x * g * (a4 - 1) - vmA x * a2 * a4) := by
    rw [e32]; ring
  have t1 : 0 < vmA x * a2 * (a4 * (a1 + c1 - 1) - a1) := mul_pos (mul_pos hA pa2) hK
  have t2 : 0 ≤ (a4 - 1) * vmB x * b1 * (b2 - 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hB.le) pb1.le) (by linarith)
  have t3 : 0 ≤ (1 - c1) * (vmA x * a2 * a4 - vmC x * g * (a4 - 1)) :=
    mul_nonneg (by linarith) (by linarith [hreg'])
  have hneg : (a4 - 1) * ⟪x 3 - x 2, x 1 - x 6⟫ < 0 := by linarith [hkey, t1, t2, t3]
  have hD : ⟪x 3 - x 2, x 1 - x 6⟫ < 0 := by
    by_contra h; push Not at h
    linarith only [mul_nonneg (by linarith : (0 : ℝ) ≤ a4 - 1) h, ha4, hkey, t1, t2, t3, h]
  rw [inner_sub_left] at hD
  linarith

theorem k0r4x_b1c1 (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x) (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4)) (hq1 : q < 1)
    (hB2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3) : b1 + c1 < 1 := by
  obtain ⟨-, -, hD⟩ := k0fc_frame_facts F h3
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨-, hF06, -⟩ := k0ws_fac F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  have hB2' : 0 < -(a1 * (1 - q) + p * (b1 + c1 - 1)) / (a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2) := by
    rw [← k0r4w_B2 hD a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hF06]; exact hB2
  have hnum : 0 < -(a1 * (1 - q) + p * (b1 + c1 - 1)) := by
    by_contra hneg; push Not at hneg
    have := div_nonpos_of_nonpos_of_nonneg hneg hF06.le
    linarith
  exact k0R4_b1c1 (by linarith) pa1 hq1 pp

end Minimality.T24.K0fc
