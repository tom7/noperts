module

public import Minimality.Type24OffOB1K0Branch2b1

/-!
# Type 24 `K0`: Branch 2b2 of the K0 closer, view `5:203` (job K0MAIN part 5, 2026-12-01)

`k0_dec2`: from `kJ = 0` and the K0 decomposition of `x6 - x4`, the same decomposition of `x2 - x4` along `e45` and `N 3`.
`lexAny_of_v5203_2b2` (Carbon A120 Subbranch 2b2): `Delta_K < 0`, `b5 > 1`, `th2 > 1`, `max(w0, w3) > w5` (no condition on `c4`):
the view `5:203` = lex `(x2 - x5, x5 - x0, x5 - x3)`, rim `0 6 3 5`, closes by mixed diagonals, using
`L NN (z_u - z_5) = NN (<x2 - x4, e> - L)(w_u - w_5)` (u = 0, 3) and Radon `min(w0, w3) < w5`.  Proof by a Haiku agent (trial round 4).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- Pure coordinate core: `y` with `N ⟂ e`, `det(e,y,u) = 0`, `N·u ≠ 0` and the decomposition of `u`
gives the decomposition of `y`. -/
theorem k0p5_core (e0 e1 e2 N0 N1 N2 y0 y1 y2 u0 u1 u2 L P F uE yE G : ℝ)
    (hL : L = e0*e0 + e1*e1 + e2*e2) (hP : P = N0*N0 + N1*N1 + N2*N2)
    (hF : F = N0*u0 + N1*u1 + N2*u2) (huE : uE = u0*e0 + u1*e1 + u2*e2)
    (hyE : yE = y0*e0 + y1*e1 + y2*e2) (hG : G = N0*y0 + N1*y1 + N2*y2)
    (hen : e0*N0 + e1*N1 + e2*N2 = 0) (hLne : L ≠ 0) (hFne : F ≠ 0)
    (hdet : (e1*y2 - e2*y1)*u0 + (e2*y0 - e0*y2)*u1 + (e0*y1 - e1*y0)*u2 = 0)
    (hu0 : L*P*u0 = uE*P*e0 + L*F*N0) (hu1 : L*P*u1 = uE*P*e1 + L*F*N1)
    (hu2 : L*P*u2 = uE*P*e2 + L*F*N2) :
    L*P*y0 = yE*P*e0 + L*G*N0 ∧ L*P*y1 = yE*P*e1 + L*G*N1 ∧ L*P*y2 = yE*P*e2 + L*G*N2 := by
  subst hL hP hF huE hyE hG
  have h1 : ((e0*e0 + e1*e1 + e2*e2) * (N0*u0 + N1*u1 + N2*u2)) *
      ((e1*N2 - e2*N1)*y0 + (e2*N0 - e0*N2)*y1 + (e0*N1 - e1*N0)*y2) = 0 := by
    linear_combination (e1*y2 - e2*y1) * hu0 + (e2*y0 - e0*y2) * hu1 + (e0*y1 - e1*y0) * hu2
      - ((e0*e0 + e1*e1 + e2*e2) * (N0*N0 + N1*N1 + N2*N2)) * hdet
  have hyc : (e1*N2 - e2*N1)*y0 + (e2*N0 - e0*N2)*y1 + (e0*N1 - e1*N0)*y2 = 0 :=
    (mul_eq_zero.1 h1).resolve_left (mul_ne_zero hLne hFne)
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (e1*N2 - e2*N1) * hyc + ((e0*N0 + e1*N1 + e2*N2)*y0
      - (N0*y0 + N1*y1 + N2*y2)*e0 - (y0*e0 + y1*e1 + y2*e2)*N0) * hen
  · linear_combination (e2*N0 - e0*N2) * hyc + ((e0*N0 + e1*N1 + e2*N2)*y1
      - (N0*y0 + N1*y1 + N2*y2)*e1 - (y0*e0 + y1*e1 + y2*e2)*N1) * hen
  · linear_combination (e0*N1 - e1*N0) * hyc + ((e0*N0 + e1*N1 + e2*N2)*y2
      - (N0*y0 + N1*y1 + N2*y2)*e2 - (y0*e0 + y1*e1 + y2*e2)*N2) * hen

/-- `N3 ⟂ x5 - x4` (facet 3 contains `x4`, `x5`). -/
theorem k0p5_N3e (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, x 5 - x 4⟫ = 0 := by
  rw [← F.hN, F.zero 3 5 (by decide), F.zero 3 4 (by decide), sub_self]

/-- The decomposition of `x2 - x4` along `e` and `N 3` (from `kJ = 0` and the decomposition of `x6 - x4`). -/
theorem k0_dec2 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hdecK : (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 6 - x 4) =
      (⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6)) • F.N 3) :
    (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 2 - x 4) =
      (⟪x 2 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 2)) • F.N 3 := by
  have hLpos : 0 < ‖x 5 - x 4‖ ^ 2 := pow_pos (norm_pos_iff.2 (k0p3_ne F 5 4 (by decide))) 2
  have hf6 : F.f 3 (x 6) = ⟪F.N 3, x 6 - x 4⟫ := by rw [← F.hN, F.zero 3 4 (by decide), sub_zero]
  have hf2 : F.f 3 (x 2) = ⟪F.N 3, x 2 - x 4⟫ := (k0p2_facet3_two_eq F).symm
  have hFne : ⟪F.N 3, x 6 - x 4⟫ ≠ 0 := by rw [← hf6]; exact (k0p2_facet3_six_neg F).ne
  have hLn : ‖x 5 - x 4‖ ^ 2 = ⟪x 5 - x 4, x 5 - x 4⟫ := (real_inner_self_eq_norm_sq _).symm
  have hdetc : det3 (x 5 - x 4) (x 2 - x 4) (x 6 - x 4) = 0 := by
    unfold det3 at hkJ ⊢
    rw [k0s3_inner] at hkJ ⊢
    simp [cross, PiLp.sub_apply] at hkJ ⊢
    linear_combination -hkJ
  have hdet : (((x 5 1 - x 4 1) * (x 2 2 - x 4 2) - (x 5 2 - x 4 2) * (x 2 1 - x 4 1)) * (x 6 0 - x 4 0)
      + ((x 5 2 - x 4 2) * (x 2 0 - x 4 0) - (x 5 0 - x 4 0) * (x 2 2 - x 4 2)) * (x 6 1 - x 4 1)
      + ((x 5 0 - x 4 0) * (x 2 1 - x 4 1) - (x 5 1 - x 4 1) * (x 2 0 - x 4 0)) * (x 6 2 - x 4 2)) = 0 := by
    have h := hdetc
    unfold det3 at h
    simp [cross, PiLp.sub_apply, k0s3_inner] at h
    linear_combination h
  have hen : (x 5 0 - x 4 0) * F.N 3 0 + (x 5 1 - x 4 1) * F.N 3 1 + (x 5 2 - x 4 2) * F.N 3 2 = 0 := by
    have h := k0p5_N3e F
    simp only [k0s3_inner, PiLp.sub_apply] at h
    linear_combination h
  have hdk := congrArg (fun v => v 0) hdecK
  have hdk1 := congrArg (fun v => v 1) hdecK
  have hdk2 := congrArg (fun v => v 2) hdecK
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul] at hdk hdk1 hdk2
  rw [hf6] at hdk hdk1 hdk2
  obtain ⟨h0, h1, h2⟩ := k0p5_core (x 5 0 - x 4 0) (x 5 1 - x 4 1) (x 5 2 - x 4 2)
    (F.N 3 0) (F.N 3 1) (F.N 3 2) (x 2 0 - x 4 0) (x 2 1 - x 4 1) (x 2 2 - x 4 2)
    (x 6 0 - x 4 0) (x 6 1 - x 4 1) (x 6 2 - x 4 2)
    (‖x 5 - x 4‖ ^ 2) ⟪F.N 3, F.N 3⟫ ⟪F.N 3, x 6 - x 4⟫ ⟪x 6 - x 4, x 5 - x 4⟫ ⟪x 2 - x 4, x 5 - x 4⟫
    ⟪F.N 3, x 2 - x 4⟫
    (by rw [hLn]; simp only [k0s3_inner, PiLp.sub_apply])
    (by simp only [k0s3_inner])
    (by simp only [k0s3_inner, PiLp.sub_apply])
    (by simp only [k0s3_inner, PiLp.sub_apply])
    (by simp only [k0s3_inner, PiLp.sub_apply])
    (by simp only [k0s3_inner, PiLp.sub_apply])
    hen hLpos.ne' hFne hdet
    (by linear_combination hdk) (by linear_combination hdk1) (by linear_combination hdk2)
  rw [hf2]
  apply k0d_vec
  · simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    linear_combination h0
  · simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    linear_combination h1
  · simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    linear_combination h2

/-- Pairing of the decomposition of `x2 - x4` with `x u - x5` (`u = 0, 3`). -/
theorem k0p5_key (F : S0xFac 9 s0x_S24 x)
    (hdec2 : (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 2 - x 4) =
      (⟪x 2 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 2)) • F.N 3)
    (u : Fin 7) (hu : u = 0 ∨ u = 3) :
    (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) * (⟪x u, x 2 - x 5⟫ - ⟪x 5, x 2 - x 5⟫) =
      (⟪F.N 3, F.N 3⟫ * (⟪x 2 - x 4, x 5 - x 4⟫ - ‖x 5 - x 4‖ ^ 2)) * ⟪x 5 - x 4, x u - x 5⟫ := by
  have hv := congrArg (fun w => ⟪w, x u - x 5⟫) hdec2
  simp only [inner_add_left, real_inner_smul_left] at hv
  have hN0 : ⟪F.N 3, x u - x 5⟫ = 0 := by
    rcases hu with rfl | rfl
    · rw [← F.hN, F.zero 3 0 (by decide), F.zero 3 5 (by decide), sub_self]
    · rw [← F.hN, F.zero 3 3 (by decide), F.zero 3 5 (by decide), sub_self]
  rw [hN0, mul_zero, add_zero] at hv
  have e : x 2 - x 4 = (x 2 - x 5) + (x 5 - x 4) := by abel
  have a1 : ⟪x 2 - x 4, x u - x 5⟫ = ⟪x u, x 2 - x 5⟫ - ⟪x 5, x 2 - x 5⟫ + ⟪x 5 - x 4, x u - x 5⟫ := by
    rw [e, inner_add_left]
    have c0 := real_inner_comm (x u - x 5) (x 2 - x 5)
    have c1 : ⟪x u - x 5, x 2 - x 5⟫ = ⟪x u, x 2 - x 5⟫ - ⟪x 5, x 2 - x 5⟫ := inner_sub_left _ _ _
    linarith
  rw [a1] at hv
  linear_combination hv

theorem k0p5_wd (u : Fin 7) :
    ⟪x 5 - x 4, x u - x 5⟫ = ⟪x u, x 5 - x 4⟫ - ⟪x 5, x 5 - x 4⟫ := by
  have c0 := real_inner_comm (x u - x 5) (x 5 - x 4)
  have c1 : ⟪x u - x 5, x 5 - x 4⟫ = ⟪x u, x 5 - x 4⟫ - ⟪x 5, x 5 - x 4⟫ := inner_sub_left _ _ _
  linarith

theorem k0p5_sgn_neg {a b z w : ℝ} (ha : 0 < a) (hb : 0 < b) (key : a * z = b * w) (hw : w < 0) : z < 0 := by
  have h : a * z < 0 := by rw [key]; exact mul_neg_of_pos_of_neg hb hw
  exact neg_of_mul_neg_right h ha.le

theorem k0p5_sgn_pos {a b z w : ℝ} (ha : 0 < a) (hb : 0 < b) (key : a * z = b * w) (hw : 0 < w) : 0 < z := by
  have h : 0 < a * z := by rw [key]; exact mul_pos hb hw
  exact pos_of_mul_pos_right h ha.le

/-- Radon: one of `<x0 - x5, e>`, `<x3 - x5, e>` is negative (with `e = x5 - x4`). -/
theorem k0p5_min (x : Fin 7 → ℝ³) (s t : ℝ) (hs : 0 < s) (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hL : 0 < ‖x 5 - x 4‖ ^ 2) :
    ⟪x 5 - x 4, x 0 - x 5⟫ < 0 ∨ ⟪x 5 - x 4, x 3 - x 5⟫ < 0 := by
  have R := k0p2_radon_e x s t hdec (x 5 - x 4)
  have e := k0p2_e_eq x
  have hsL : s * ⟪x 5, x 5 - x 4⟫ - s * ⟪x 4, x 5 - x 4⟫ = s * ‖x 5 - x 4‖ ^ 2 := by
    rw [← mul_sub, e]
  have w0 : ⟪x 5 - x 4, x 0 - x 5⟫ = ⟪x 0, x 5 - x 4⟫ - ⟪x 5, x 5 - x 4⟫ := by
    have c0 := real_inner_comm (x 0 - x 5) (x 5 - x 4)
    have c1 : ⟪x 0 - x 5, x 5 - x 4⟫ = ⟪x 0, x 5 - x 4⟫ - ⟪x 5, x 5 - x 4⟫ := inner_sub_left _ _ _
    linarith
  have w3 : ⟪x 5 - x 4, x 3 - x 5⟫ = ⟪x 3, x 5 - x 4⟫ - ⟪x 5, x 5 - x 4⟫ := by
    have c0 := real_inner_comm (x 3 - x 5) (x 5 - x 4)
    have c1 : ⟪x 3 - x 5, x 5 - x 4⟫ = ⟪x 3, x 5 - x 4⟫ - ⟪x 5, x 5 - x 4⟫ := inner_sub_left _ _ _
    linarith
  rw [w0, w3]
  by_contra h
  push Not at h
  obtain ⟨h0, h3⟩ := h
  have hm : 0 ≤ s + t - 1 := by linarith
  nlinarith [mul_nonneg hm (sub_nonneg.2 h0), mul_pos hs hL]

/-! ### Facet signs of the view `5:203` -/

theorem k0p5_fa0 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 0, x 2 - x 5⟫ := by
  rw [← F.hN, F.zero 0 2 (by decide)]; linarith [F.neg 0 5 (by decide)]

theorem k0p5_fa5 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 5, x 2 - x 5⟫ := by
  rw [← F.hN, F.zero 5 2 (by decide)]; linarith [F.neg 5 5 (by decide)]

theorem k0p5_fa7 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 7, x 2 - x 5⟫ := by
  rw [← F.hN, F.zero 7 2 (by decide)]; linarith [F.neg 7 5 (by decide)]

theorem k0p5_fa1 (F : S0xFac 9 s0x_S24 x) (hb5 : 1 < oblX2 x 5) : 0 < ⟪F.N 1, x 2 - x 5⟫ := by
  have e := fac_eval F 1 5
  rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e
  have hn := F.neg 1 2 (by decide)
  rw [← F.hN]
  nlinarith [mul_pos (sub_pos.2 hb5) (neg_pos.2 hn)]

theorem k0p5_fa3 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, x 2 - x 5⟫ < 0 := by
  rw [← F.hN, F.zero 3 5 (by decide), sub_zero]; exact F.neg 3 2 (by decide)

theorem k0p5_fa4 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hD : k0DK x < 0) : ⟪F.N 4, x 2 - x 5⟫ < 0 := by
  have h := k0_S48_4 F hkJ
  have ha : 0 < oblX0 x 4 := (M4.type24OfFac F).X0_pos (v := 4) (by decide)
  have hR : k0DK x * (-F.f 4 (x 2)) < 0 := mul_neg_of_neg_of_pos hD (by linarith [F.neg 4 2 (by decide)])
  have h2 : oblX0 x 4 * ⟪F.N 4, x 2 - x 5⟫ < 0 := by rw [h]; exact hR
  exact neg_of_mul_neg_right h2 ha.le

theorem k0p5_fa8 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hD : k0DK x < 0) : ⟪F.N 8, x 2 - x 5⟫ < 0 := by
  have h := k0_S48_8 F hkJ
  have ha : 0 < oblX0 x 4 := (M4.type24OfFac F).X0_pos (v := 4) (by decide)
  have hR : k0DK x * (-F.f 8 (x 2)) < 0 := mul_neg_of_neg_of_pos hD (by linarith [F.neg 8 2 (by decide)])
  have h2 : oblX0 x 4 * ⟪F.N 8, x 2 - x 5⟫ < 0 := by rw [h]; exact hR
  exact neg_of_mul_neg_right h2 ha.le

theorem k0p5_fa6 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 6, x 5 - x 0⟫ := by
  rw [← F.hN, F.zero 6 5 (by decide)]; linarith [F.neg 6 0 (by decide)]

theorem k0p5_fa2 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 2, x 5 - x 3⟫ := by
  rw [← F.hN, F.zero 2 5 (by decide)]; linarith [F.neg 2 3 (by decide)]

/-! ### The view `5:203` = lex `(x2 - x5, x5 - x0, x5 - x3)` at vertex 5, rim `0 6 3 5` -/

abbrev k0p5L : Fin 3 → Lev := ![.pair 2 5, .pair 5 0, .pair 5 3]
def k0p5Rim : ZMod 4 → Fin 7 := ![0, 6, 3, 5]
def k0p5U : Finset (Fin 9) := {0, 1, 2, 5, 6, 7}
def k0p5Dn : Finset (Fin 9) := {3, 4, 8}

theorem k0p5_lt (F : S0xFac 9 s0x_S24 x) (a b : Fin 7) (h : ⟪x a, x 2 - x 5⟫ < ⟪x b, x 2 - x 5⟫) :
    LexLt3 (lexZ F k0p5L ![0, 0, 0] a) (lexZ F k0p5L ![0, 0, 0] b) :=
  Or.inl (sub_pos.2 h)

theorem lexAny_of_v5203_2b2 {s t : ℝ} (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hdecK : (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 6 - x 4) =
      (⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6)) • F.N 3)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (hst : 1 < s + t)
    (hD : k0DK x < 0) (hb5 : 1 < oblX2 x 5)
    (hth2 : ‖x 5 - x 4‖ ^ 2 < ⟪x 2 - x 4, x 5 - x 4⟫)
    (hmax : ⟪x 5, x 5 - x 4⟫ < ⟪x 0, x 5 - x 4⟫ ∨ ⟪x 5, x 5 - x 4⟫ < ⟪x 3, x 5 - x 4⟫) :
    Gen.LexAny F := by
  have hdec2 := k0_dec2 F hkJ hdecK
  have hL : 0 < ‖x 5 - x 4‖ ^ 2 := pow_pos (norm_pos_iff.2 (k0p3_ne F 5 4 (by decide))) 2
  have hNN := k0p2_NN_pos F
  have hyE : 0 < ⟪x 2 - x 4, x 5 - x 4⟫ - ‖x 5 - x 4‖ ^ 2 := by linarith
  have hB : 0 < ⟪F.N 3, F.N 3⟫ * (⟪x 2 - x 4, x 5 - x 4⟫ - ‖x 5 - x 4‖ ^ 2) := mul_pos hNN hyE
  have hA : 0 < ‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫ := mul_pos hL hNN
  have K0' := k0p5_key F hdec2 0 (Or.inl rfl)
  have K3' := k0p5_key F hdec2 3 (Or.inr rfl)
  have hmin := k0p5_min x s t hs hst hdec hL
  have c1 : LexLt3 (lexZ F k0p5L ![0, 0, 0] 0) (lexZ F k0p5L ![0, 0, 0] 5) ∨
      LexLt3 (lexZ F k0p5L ![0, 0, 0] 3) (lexZ F k0p5L ![0, 0, 0] 5) := by
    rcases hmin with h | h
    · left; apply k0p5_lt F
      linarith [k0p5_sgn_neg hA hB K0' h]
    · right; apply k0p5_lt F
      linarith [k0p5_sgn_neg hA hB K3' h]
  have c2 : LexLt3 (lexZ F k0p5L ![0, 0, 0] 5) (lexZ F k0p5L ![0, 0, 0] 0) ∨
      LexLt3 (lexZ F k0p5L ![0, 0, 0] 5) (lexZ F k0p5L ![0, 0, 0] 3) := by
    rcases hmax with h | h
    · left; apply k0p5_lt F
      linarith [k0p5_sgn_pos hA hB K0' (by rw [k0p5_wd]; linarith)]
    · right; apply k0p5_lt F
      linarith [k0p5_sgn_pos hA hB K3' (by rw [k0p5_wd]; linarith)]
  exact lexAny_of_view F k0p5L ![0, 0, 0] k0p5Rim k0p5U k0p5Dn
    [(0, 0, .pos), (5, 0, .pos), (7, 0, .pos), (1, 0, .pos), (3, 0, .neg), (4, 0, .neg), (8, 0, .neg),
      (6, 1, .pos), (2, 2, .pos)]
    ⟨k0p5_fa0 F, k0p5_fa5 F, k0p5_fa7 F, k0p5_fa1 F hb5, k0p5_fa3 F, k0p5_fa4 F hkJ hD,
      k0p5_fa8 F hkJ hD, k0p5_fa6 F, k0p5_fa2 F⟩
    [] trivial [] trivial [[(0, 5), (3, 5)], [(5, 0), (5, 3)]] ⟨c1, c2⟩ (by decide)

end Minimality.T24.OSpec
