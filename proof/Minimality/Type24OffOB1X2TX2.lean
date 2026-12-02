module

public import Minimality.Type24OffOB1Res29

/-!
# Type24OffOB1X2TX2

B1T X2 tie closer XX2: x2_tx2 (view 5:023:+++; nopert229 notes/RISK-OFFOB1-1201.md X2 TIES SPEC). View L = (lev 0-5, 2-5, 3-5), cycle 0,2,6,4; facets 5 (pos or zero when a5 = 1), 7 and 8 via b1tx2_f50 and x2_f8; rim facts from the tie, sp4_c_pos, b1tx2_e5, and kappa = <x6-x2, x2-x0> < 0. kappa is derived by solving the two tie equations: Delta*u0 = n*W, p*Delta = W*(q-r) (hX gives Delta <= 0), Delta != 0, Lambda > 0, Delta*kappa = n*Lambda, with W < 0 from a1t_pos and b3, b4. Pure algebra in x2_alg; geometry in x2_kappa. (workflow x2-ties-v3: haiku:PROVED).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.M4

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

def x2Cyc : ZMod 4 → Fin 7 := ![0, 2, 6, 4]
def x2U : Finset (Fin 9) := {0, 1, 4, 5}
def x2Dn : Finset (Fin 9) := {2, 3, 6, 7, 8}

/-- Pure real algebra of the tie: `Delta * u0 = n W`, `Delta * kappa = n Lambda`. -/
theorem x2_alg (a4 a5 b4 b5 c4 c5 p q r u0 u2 n : ℝ)
    (E4 : (a4 - 1) * u0 + (b4 + c4) * u2 + c4 * n = 0)
    (E5 : (a5 - 1) * u0 + (b5 + c5) * u2 + c5 * n = 0)
    (F4 : b4 * q + c4 * r = (a4 + b4 + c4 - 1) * p)
    (F5 : b5 * q + c5 * r = (a5 + b5 + c5 - 1) * p)
    (hp : p < 0) (hq : q < 0) (hn : 0 < n) (hW : b4 * c5 - b5 * c4 < 0) (hX : q ≤ r) :
    u2 - u0 < 0 := by
  have h1 : ((a4 - 1) * (b5 + c5) - (a5 - 1) * (b4 + c4)) * u0 = n * (b4 * c5 - b5 * c4) := by
    linear_combination (b5 + c5) * E4 - (b4 + c4) * E5
  have h2 : p * ((a4 - 1) * (b5 + c5) - (a5 - 1) * (b4 + c4)) = (b4 * c5 - b5 * c4) * (q - r) := by
    linear_combination (-(b5 + c5)) * F4 + (b4 + c4) * F5
  have h3 : (u2 - u0) * ((a4 - 1) * (b5 + c5) - (a5 - 1) * (b4 + c4))
      = n * (c4 * (a5 + b5 + c5 - 1) - c5 * (a4 + b4 + c4 - 1)) := by
    linear_combination ((a4 - 1) + (b4 + c4)) * E5 - ((a5 - 1) + (b5 + c5)) * E4
  have h4' : q * (b4 * c5 - b5 * c4)
      = -p * (c4 * (a5 + b5 + c5 - 1) - c5 * (a4 + b4 + c4 - 1)) := by
    linear_combination c5 * F4 - c4 * F5
  have hΔ : (a4 - 1) * (b5 + c5) - (a5 - 1) * (b4 + c4) ≤ 0 := by
    nlinarith [mul_nonneg (neg_nonneg.2 hW.le) (sub_nonneg.2 hX)]
  have hΔne : (a4 - 1) * (b5 + c5) - (a5 - 1) * (b4 + c4) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    nlinarith [mul_neg_of_pos_of_neg hn hW]
  have hΔlt : (a4 - 1) * (b5 + c5) - (a5 - 1) * (b4 + c4) < 0 := lt_of_le_of_ne hΔ hΔne
  have hΛ : 0 < c4 * (a5 + b5 + c5 - 1) - c5 * (a4 + b4 + c4 - 1) := by
    nlinarith [mul_pos_of_neg_of_neg hq hW]
  have hprod : 0 < n * (c4 * (a5 + b5 + c5 - 1) - c5 * (a4 + b4 + c4 - 1)) := mul_pos hn hΛ
  by_contra hc
  have hc' := not_lt.mp hc
  nlinarith [mul_nonneg hc' (neg_nonneg.2 hΔlt.le)]

theorem x2_W (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) :
    oblX2 x 4 * oblX6 x 5 - oblX2 x 5 * oblX6 x 4 < 0 := by
  obtain ⟨hb4, hc4, hb5, hc5⟩ := a1t_pos F
  have ha4 : 0 < oblX0 x 4 := by linarith
  have ha5 : 0 < oblX0 x 5 := by linarith
  have P1 : 0 < (oblX0 x 4 * oblX2 x 5) * (oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) :=
    mul_pos (mul_pos ha4 hb5) b4
  have P2 : 0 < (oblX0 x 4 * oblX6 x 5) * (oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) :=
    mul_pos (mul_pos ha4 hc5) b3
  have P3 : 0 < oblX0 x 4 * oblX0 x 5 := mul_pos ha4 ha5
  by_contra hc
  have hc' := not_lt.mp hc
  nlinarith [mul_nonneg P3.le hc']

theorem x2_f5 (F : S0xFac 9 s0x_S24 x) : F.f 5 (x 5) = oblX0 x 5 * F.f 5 (x 0) := by
  have f := Minimality.T24.M4.fac_eval F 5 5
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at f
  rw [f]
  ring

theorem x2_f8 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1) (ht : 0 < t) :
    F.f 8 (x 0) < F.f 8 (x 5) := by
  have h := congrArg (fun v => ⟪F.N 8, v⟫) hd
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub, F.zero 8 3 (by decide),
    F.zero 8 4 (by decide)] at h
  have a0 := F.neg 8 0 (by decide)
  have : 0 < t * (F.f 8 (x 5) - F.f 8 (x 0)) := by
    nlinarith [mul_pos (sub_pos.2 hs1) (neg_pos.2 a0)]
  exact sub_pos.mp (pos_of_mul_pos_right this ht.le)

theorem x2_ff_pos (F : S0xFac 9 s0x_S24 x) (h5' : 1 < oblX0 x 5) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1) (ht : 0 < t) :
    FacFacts F ![Lev.pair 0 5, Lev.pair 2 5, Lev.pair 3 5] ![0, 0, 0]
      [(5, 0, .pos), (7, 0, .neg), (8, 0, .neg)] := by
  unfold FacFacts AllP
  refine ⟨?_, ?_, ?_⟩
  · show 0 < ⟪F.N 5, x 0 - x 5⟫
    rw [F.inner_sub 5 0 5, x2_f5 F]
    have a0 := F.neg 5 0 (by decide)
    nlinarith [mul_pos (sub_pos.2 h5') (neg_pos.2 a0)]
  · show ⟪F.N 7, x 0 - x 5⟫ < 0
    rw [F.inner_sub 7 0 5]
    have := b1tx2_f50 F hd hs1
    linarith
  · show ⟪F.N 8, x 0 - x 5⟫ < 0
    rw [F.inner_sub 8 0 5]
    have := x2_f8 F hd hs1 ht
    linarith

theorem x2_ff_zero (F : S0xFac 9 s0x_S24 x) (h5' : 1 = oblX0 x 5) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1) (ht : 0 < t) :
    FacFacts F ![Lev.pair 0 5, Lev.pair 2 5, Lev.pair 3 5] ![0, 0, 0]
      [(5, 0, .zero), (7, 0, .neg), (8, 0, .neg)] := by
  unfold FacFacts AllP
  refine ⟨?_, ?_, ?_⟩
  · show ⟪F.N 5, x 0 - x 5⟫ = 0
    rw [F.inner_sub 5 0 5, x2_f5 F, ← h5']
    ring
  · show ⟪F.N 7, x 0 - x 5⟫ < 0
    rw [F.inner_sub 7 0 5]
    have := b1tx2_f50 F hd hs1
    linarith
  · show ⟪F.N 8, x 0 - x 5⟫ < 0
    rw [F.inner_sub 8 0 5]
    have := x2_f8 F hd hs1 ht
    linarith

theorem x2_rf (F : S0xFac 9 s0x_S24 x) (hc : 0 < ⟪x 4 - x 0, x 5 - x 0⟫)
    (htie : ⟪x 2, x 5 - x 0⟫ = ⟪x 4, x 5 - x 0⟫) (hE : ⟪x 5 - x 0, x 6 - x 2⟫ = 0)
    (hK : ⟪x 6 - x 2, x 2 - x 0⟫ < 0) :
    RimFacts F ![Lev.pair 0 5, Lev.pair 2 5, Lev.pair 3 5] ![0, 0, 0]
      [[(2, 0, 0, .neg)], [(4, 0, 0, .neg)], [(6, 2, 0, .zero)], [(6, 2, 1, .neg)]] := by
  have A2 : ⟪x 2, x 0 - x 5⟫ = -⟪x 2, x 5 - x 0⟫ := by
    rw [show x 0 - x 5 = -(x 5 - x 0) by abel, inner_neg_right]
  have A4 : ⟪x 4, x 0 - x 5⟫ = -⟪x 4, x 5 - x 0⟫ := by
    rw [show x 0 - x 5 = -(x 5 - x 0) by abel, inner_neg_right]
  have A0 : ⟪x 0, x 0 - x 5⟫ = -⟪x 0, x 5 - x 0⟫ := by
    rw [show x 0 - x 5 = -(x 5 - x 0) by abel, inner_neg_right]
  have C : ⟪x 4 - x 0, x 5 - x 0⟫ = ⟪x 4, x 5 - x 0⟫ - ⟪x 0, x 5 - x 0⟫ :=
    inner_sub_left _ _ _
  have hw5 : ⟪x 6 - x 2, x 5 - x 0⟫ = 0 := by
    rw [real_inner_comm]
    exact hE
  have A6 : ⟪x 6 - x 2, x 0 - x 5⟫ = -⟪x 6 - x 2, x 5 - x 0⟫ := by
    rw [show x 0 - x 5 = -(x 5 - x 0) by abel, inner_neg_right]
  have B6 : ⟪x 6 - x 2, x 0 - x 5⟫ = ⟪x 6, x 0 - x 5⟫ - ⟪x 2, x 0 - x 5⟫ :=
    inner_sub_left _ _ _
  have D : ⟪x 6 - x 2, x 2 - x 5⟫ = ⟪x 6 - x 2, x 2 - x 0⟫ - ⟪x 6 - x 2, x 5 - x 0⟫ := by
    rw [show x 2 - x 5 = (x 2 - x 0) - (x 5 - x 0) by abel, inner_sub_right]
  have B7 : ⟪x 6 - x 2, x 2 - x 5⟫ = ⟪x 6, x 2 - x 5⟫ - ⟪x 2, x 2 - x 5⟫ :=
    inner_sub_left _ _ _
  unfold RimFacts CnfP AllP AnyP
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ⟪x 2, x 0 - x 5⟫ < ⟪x 0, x 0 - x 5⟫
    linarith
  · show ⟪x 4, x 0 - x 5⟫ < ⟪x 0, x 0 - x 5⟫
    linarith
  · show ⟪x 6, x 0 - x 5⟫ = ⟪x 2, x 0 - x 5⟫
    linarith
  · show ⟪x 6, x 2 - x 5⟫ < ⟪x 2, x 2 - x 5⟫
    linarith

theorem x2_kappa (F : S0xFac 9 s0x_S24 x) (hT : ⟪x 2 - x 6, x 4 - x 0⟫ = 0)
    (hE : ⟪x 5 - x 0, x 6 - x 2⟫ = 0) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (hX : F.f 3 (x 2) ≤ F.f 3 (x 6)) :
    ⟪x 6 - x 2, x 2 - x 0⟫ < 0 := by
  have T := Minimality.T24.M4.type24OfFac F
  have R4 : x 4 - x 1 = oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1)
      + oblX6 x 4 • (x 6 - x 1) := by
    rw [T.rep 4]; module
  have R5 : x 5 - x 1 = oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1)
      + oblX6 x 5 • (x 6 - x 1) := by
    rw [T.rep 5]; module
  have hw4' : ⟪x 4 - x 0, x 2 - x 6⟫ = 0 := (real_inner_comm (x 2 - x 6) (x 4 - x 0)).trans hT
  have hw4 : ⟪x 4 - x 0, x 6 - x 2⟫ = 0 := by
    rw [show x 6 - x 2 = -(x 2 - x 6) by abel, inner_neg_right, hw4', neg_zero]
  have hw0 : x 6 - x 2 ≠ 0 := ViewGen.sub_ne_zero_of_ne F (by decide)
  have hn : 0 < ⟪x 6 - x 2, x 6 - x 2⟫ := real_inner_self_pos.mpr hw0
  have hx6 : ⟪x 6 - x 1, x 6 - x 2⟫ = ⟪x 2 - x 1, x 6 - x 2⟫ + ⟪x 6 - x 2, x 6 - x 2⟫ := by
    rw [show x 6 - x 1 = (x 2 - x 1) + (x 6 - x 2) by abel, inner_add_left]
  have r4 : ⟪x 4 - x 1, x 6 - x 2⟫ = oblX0 x 4 * ⟪x 0 - x 1, x 6 - x 2⟫
      + oblX2 x 4 * ⟪x 2 - x 1, x 6 - x 2⟫ + oblX6 x 4 * ⟪x 6 - x 1, x 6 - x 2⟫ := by
    rw [R4]
    simp only [inner_add_left, real_inner_smul_left]
  have r5 : ⟪x 5 - x 1, x 6 - x 2⟫ = oblX0 x 5 * ⟪x 0 - x 1, x 6 - x 2⟫
      + oblX2 x 5 * ⟪x 2 - x 1, x 6 - x 2⟫ + oblX6 x 5 * ⟪x 6 - x 1, x 6 - x 2⟫ := by
    rw [R5]
    simp only [inner_add_left, real_inner_smul_left]
  have g4 : ⟪x 4 - x 1, x 6 - x 2⟫ = ⟪x 0 - x 1, x 6 - x 2⟫ := by
    rw [show x 4 - x 1 = (x 0 - x 1) + (x 4 - x 0) by abel, inner_add_left, hw4, add_zero]
  have g5 : ⟪x 5 - x 1, x 6 - x 2⟫ = ⟪x 0 - x 1, x 6 - x 2⟫ := by
    rw [show x 5 - x 1 = (x 0 - x 1) + (x 5 - x 0) by abel, inner_add_left, hE, add_zero]
  have E4 : (oblX0 x 4 - 1) * ⟪x 0 - x 1, x 6 - x 2⟫
      + (oblX2 x 4 + oblX6 x 4) * ⟪x 2 - x 1, x 6 - x 2⟫ + oblX6 x 4 * ⟪x 6 - x 2, x 6 - x 2⟫
      = 0 := by
    linear_combination g4 - r4 - oblX6 x 4 * hx6
  have E5 : (oblX0 x 5 - 1) * ⟪x 0 - x 1, x 6 - x 2⟫
      + (oblX2 x 5 + oblX6 x 5) * ⟪x 2 - x 1, x 6 - x 2⟫ + oblX6 x 5 * ⟪x 6 - x 2, x 6 - x 2⟫
      = 0 := by
    linear_combination g5 - r5 - oblX6 x 5 * hx6
  have f4 := Minimality.T24.M4.fac_eval F 3 4
  rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at f4
  have F4 : oblX2 x 4 * F.f 3 (x 2) + oblX6 x 4 * F.f 3 (x 6)
      = (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) * F.f 3 (x 1) := by
    linear_combination (-1 : ℝ) * f4
  have f5 := Minimality.T24.M4.fac_eval F 3 5
  rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at f5
  have F5 : oblX2 x 5 * F.f 3 (x 2) + oblX6 x 5 * F.f 3 (x 6)
      = (oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1) * F.f 3 (x 1) := by
    linear_combination (-1 : ℝ) * f5
  have hp : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have hq : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have hW := x2_W F h4 h5 b3 b4
  have key := x2_alg (oblX0 x 4) (oblX0 x 5) (oblX2 x 4) (oblX2 x 5) (oblX6 x 4) (oblX6 x 5)
    (F.f 3 (x 1)) (F.f 3 (x 2)) (F.f 3 (x 6)) ⟪x 0 - x 1, x 6 - x 2⟫ ⟪x 2 - x 1, x 6 - x 2⟫
    ⟪x 6 - x 2, x 6 - x 2⟫ E4 E5 F4 F5 hp hq hn hW hX
  have e : ⟪x 6 - x 2, x 2 - x 0⟫ = ⟪x 2 - x 1, x 6 - x 2⟫ - ⟪x 0 - x 1, x 6 - x 2⟫ := by
    rw [show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) by abel, inner_sub_right,
      real_inner_comm (x 2 - x 1) (x 6 - x 2), real_inner_comm (x 0 - x 1) (x 6 - x 2)]
  rw [e]
  exact key

theorem x2_tx2 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hO : ¬ H24K.SAT.OB1 x) (hC : CbarIn x)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hR : ResB1T x s) (hX : F.f 3 (x 2) ≤ F.f 3 (x 6))
    (hT : ⟪x 2 - x 6, x 4 - x 0⟫ = 0) : Gen.LexAny F := by
  have hs1 : s < 1 := hR.2.1
  have hE : ⟪x 5 - x 0, x 6 - x 2⟫ = 0 := b1tx2_e5 hR.2.2.2.2
  have hc : 0 < ⟪x 4 - x 0, x 5 - x 0⟫ := sp4_c_pos F hR.2.2.2.1
  have htie : ⟪x 2, x 5 - x 0⟫ = ⟪x 4, x 5 - x 0⟫ := hR.2.2.2.2.1
  have hK := x2_kappa F hT hE h4 h5 b3 b4 hX
  have hrf := x2_rf F hc htie hE hK
  rcases h5.lt_or_eq with h5' | h5'
  · exact lexAny_of_view F ![Lev.pair 0 5, Lev.pair 2 5, Lev.pair 3 5] ![0, 0, 0] x2Cyc x2U x2Dn
      [(5, 0, .pos), (7, 0, .neg), (8, 0, .neg)] (x2_ff_pos F h5' hd hs1 ht)
      [[(2, 0, 0, .neg)], [(4, 0, 0, .neg)], [(6, 2, 0, .zero)], [(6, 2, 1, .neg)]] hrf
      [] trivial [] trivial (by decide)
  · exact lexAny_of_view F ![Lev.pair 0 5, Lev.pair 2 5, Lev.pair 3 5] ![0, 0, 0] x2Cyc x2U x2Dn
      [(5, 0, .zero), (7, 0, .neg), (8, 0, .neg)] (x2_ff_zero F h5' hd hs1 ht)
      [[(2, 0, 0, .neg)], [(4, 0, 0, .neg)], [(6, 2, 0, .zero)], [(6, 2, 1, .neg)]] hrf
      [] trivial [] trivial (by decide)

end Minimality.T24.OSpec
