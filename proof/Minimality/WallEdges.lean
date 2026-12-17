module

public import Minimality.Tie236
public import Minimality.WallU36
public import Minimality.A20OrbitMirror

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.T24.Kenobi Minimality.B17 Minimality.LCCell Minimality.TailK2Close Minimality.T24.Corner
open Minimality.H24K.SAT (OB1)

namespace Minimality.WallEdges

variable {x : Fin 7 → ℝ³}

/-! ## notation -/

noncomputable def lam (x : Fin 7 → ℝ³) : ℝ := footLam (x 2) (x 6) (x 3)
noncomputable def mm (x : Fin 7 → ℝ³) : ℝ := oblX2 x 3 - 1 + lam x
noncomputable def hh (x : Fin 7 → ℝ³) : ℝ := oblX6 x 3 - lam x
/-- `W = -V236` -/
noncomputable def Wv (x : Fin 7 → ℝ³) : ℝ³ := (x 3 - x 2) - lam x • (x 6 - x 2)
/-- `δ = O - P` -/
noncomputable def dlt (x : Fin 7 → ℝ³) : ℝ := -⟪x 0 - x 2, Wv x⟫
/-- `χ = (A - B) . E` -/
noncomputable def chi (x : Fin 7 → ℝ³) : ℝ := ⟪x 6 - x 2, x 0 - x 2⟫

noncomputable def F5 (x : Fin 7 → ℝ³) : ℝ := oblX6 x 5 / hh x
noncomputable def L5 (x : Fin 7 → ℝ³) : ℝ := oblX0 x 5 - oblX0 x 3 * F5 x
noncomputable def F4 (x : Fin 7 → ℝ³) : ℝ :=
  (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) / (oblX0 x 3 + mm x + hh x)
noncomputable def L4 (x : Fin 7 → ℝ³) : ℝ := oblX0 x 4 - oblX0 x 3 * F4 x
noncomputable def K4 (x : Fin 7 → ℝ³) : ℝ := mm x * F4 x - oblX2 x 4

theorem Vv_eq_neg (x : Fin 7 → ℝ³) : Tie236.Vv x = -Wv x := by
  unfold Wv lam Tie236.Vv; rw [footVec_eq]; module

theorem Wv_rep (F : S0xFac 9 s0x_S24 x) :
    Wv x = oblX0 x 3 • (x 0 - x 1) + mm x • (x 2 - x 1) + hh x • (x 6 - x 1) := by
  have h3 := Minimality.Cell2LC.hrep x F 3
  unfold Wv mm hh
  rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel,
    show x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) by abel, h3]
  module

theorem mm_pos (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x) : 0 < mm x := by
  obtain ⟨c1, -⟩ := U36g.lam_bounds F hO hR
  unfold mm lam; linarith

theorem hh_pos (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x) : 0 < hh x := by
  obtain ⟨-, c2⟩ := U36g.lam_bounds F hO hR
  unfold hh lam; linarith

theorem lam_pos (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x) (hq : oblX2 x 3 ≤ 1) :
    0 < lam x := by
  obtain ⟨c1, -⟩ := U36g.lam_bounds F hO hR
  unfold lam; linarith

theorem lam_lt_one (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x) (hr : oblX6 x 3 ≤ 1) :
    lam x < 1 := by
  obtain ⟨-, c2⟩ := U36g.lam_bounds F hO hR
  unfold lam; linarith

theorem hw3 (F : S0xFac 9 s0x_S24 x) : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1 := by
  have T := Minimality.T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (by decide)
  unfold omega3; field_simp

theorem mh_eq (F : S0xFac 9 s0x_S24 x) : mm x + hh x = oblX0 x 3 * omega3 x := by
  have := hw3 F; unfold mm hh; linarith

/-- the wall `N2 = 0` as `p + m = v h` -/
theorem wall2_eq (F : S0xFac 9 s0x_S24 x) (h2 : ⟪F.N 2, Tie236.Vv x⟫ = 0) :
    oblX0 x 3 + mm x = omega5 x * hh x := by
  rw [Tie236.n2_eq] at h2
  have f2 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  have := (mul_eq_zero.1 h2).resolve_left f2.ne
  unfold mm hh lam; linarith

/-- `N4(V) >= 0` as `p + h <= l m` -/
theorem wall4_le (F : S0xFac 9 s0x_S24 x) (h4 : 0 ≤ ⟪F.N 4, Tie236.Vv x⟫) :
    oblX0 x 3 + hh x ≤ omega4 x * mm x := by
  rw [Tie236.n4_eq] at h4
  have f4 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have : (oblX0 x 3 + (oblX6 x 3 - footLam (x 2) (x 6) (x 3)) -
      (oblX2 x 3 - 1 + footLam (x 2) (x 6) (x 3)) * omega4 x) ≤ 0 := by
    by_contra hn; push Not at hn; nlinarith [mul_neg_of_neg_of_pos f4 hn]
  unfold mm hh lam; linarith

theorem wall4_lt (F : S0xFac 9 s0x_S24 x) (h4 : 0 < ⟪F.N 4, Tie236.Vv x⟫) :
    oblX0 x 3 + hh x < omega4 x * mm x := by
  rw [Tie236.n4_eq] at h4
  have f4 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have : (oblX0 x 3 + (oblX6 x 3 - footLam (x 2) (x 6) (x 3)) -
      (oblX2 x 3 - 1 + footLam (x 2) (x 6) (x 3)) * omega4 x) < 0 := by
    by_contra hn; push Not at hn; nlinarith [mul_nonneg_of_nonpos_of_nonpos f4.le (neg_nonpos.2 hn)]
  unfold mm hh lam; linarith

theorem wall4_eq (F : S0xFac 9 s0x_S24 x) (h4 : ⟪F.N 4, Tie236.Vv x⟫ = 0) :
    oblX0 x 3 + hh x = omega4 x * mm x := by
  rw [Tie236.n4_eq] at h4
  have f4 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have := (mul_eq_zero.1 h4).resolve_left f4.ne
  unfold mm hh lam; linarith

/-! ## the exact wall decompositions (3), (4) -/

theorem id3 (F : S0xFac 9 s0x_S24 x) (hhp : 0 < hh x) (hwall : oblX0 x 3 + mm x = omega5 x * hh x) :
    x 5 - x 2 = F5 x • Wv x + L5 x • (x 0 - x 2) := by
  have T := Minimality.T24.M4.type24OfFac F
  have e5 := Minimality.T24.M4.eq5 F
  have c1 : oblX0 x 5 = F5 x * oblX0 x 3 + L5 x := by unfold L5; ring
  have c3 : oblX6 x 5 = F5 x * hh x := by unfold F5; field_simp
  have c2 : oblX2 x 5 = F5 x * mm x - L5 x + 1 := by
    unfold L5
    linear_combination e5 - F5 x * hwall + omega5 x * c3
  rw [Wv_rep F, show x 5 - x 2 = (x 5 - x 1) - (x 2 - x 1) by abel,
    show x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) by abel, Minimality.Cell2LC.hrep x F 5, c1, c2, c3]
  module

theorem id4 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x) :
    x 4 - x 6 = F4 x • Wv x + K4 x • (x 6 - x 2) + L4 x • (x 0 - x 6) := by
  have T := Minimality.T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (by decide)
  have hm := mm_pos F hO hR
  have hhp := hh_pos F hO hR
  have hsum : 0 < oblX0 x 3 + mm x + hh x := by linarith
  have c1 : oblX0 x 4 = F4 x * oblX0 x 3 + L4 x := by unfold L4; ring
  have c2 : oblX2 x 4 = F4 x * mm x - K4 x := by unfold K4; ring
  have c3 : oblX6 x 4 = F4 x * hh x + K4 x - L4 x + 1 := by
    have : F4 x * (oblX0 x 3 + mm x + hh x) = oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1 := by
      unfold F4; field_simp
    unfold K4 L4
    linear_combination (-1 : ℝ) * this
  rw [Wv_rep F, show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel,
    show x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) by abel,
    show x 0 - x 6 = (x 0 - x 1) - (x 6 - x 1) by abel, Minimality.Cell2LC.hrep x F 4, c1, c2, c3]
  module

/-! ## inner products -/

theorem hWE' (F : S0xFac 9 s0x_S24 x) : ⟪x 6 - x 2, Wv x⟫ = 0 := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have e26 : ⟪x 2, Tie236.Vv x⟫ = ⟪x 6, Tie236.Vv x⟫ := footVec_tie (hx.ne (by decide))
  rw [Vv_eq_neg] at e26
  rw [inner_sub_left]
  simp only [inner_neg_right] at e26
  linarith

theorem hWE (F : S0xFac 9 s0x_S24 x) : ⟪Wv x, x 6 - x 2⟫ = 0 := by
  rw [real_inner_comm]; exact hWE' F

theorem Q_pos (F : S0xFac 9 s0x_S24 x) (hS : U36g.Sig6 F) : 0 < ⟪Wv x, Wv x⟫ := by
  have hV : Wv x ≠ 0 := by
    intro h0
    have := hS.2.2.2.1
    change ⟪F.N 3, Tie236.Vv x⟫ < 0 at this
    rw [Vv_eq_neg, h0, neg_zero, inner_zero_right] at this
    exact lt_irrefl _ this
  exact real_inner_self_pos.2 hV

theorem D_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪x 6 - x 2, x 6 - x 2⟫ := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  exact real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))

theorem A5_eq (F : S0xFac 9 s0x_S24 x) (hhp : 0 < hh x) (hwall : oblX0 x 3 + mm x = omega5 x * hh x) :
    ⟪x 5 - x 0, Wv x⟫ = F5 x * ⟪Wv x, Wv x⟫ + (1 - L5 x) * dlt x := by
  have h : x 5 - x 0 = F5 x • Wv x + (L5 x - 1) • (x 0 - x 2) := by
    calc x 5 - x 0 = (x 5 - x 2) - (x 0 - x 2) := by abel
      _ = _ := by rw [id3 F hhp hwall]; module
  rw [h]; unfold dlt
  simp only [inner_add_left, real_inner_smul_left]; ring

theorem nu_eq (F : S0xFac 9 s0x_S24 x) (hhp : 0 < hh x) (hwall : oblX0 x 3 + mm x = omega5 x * hh x) :
    -⟪x 5 - x 0, x 6 - x 2⟫ = (1 - L5 x) * chi x := by
  have h : x 5 - x 0 = F5 x • Wv x + (L5 x - 1) • (x 0 - x 2) := by
    calc x 5 - x 0 = (x 5 - x 2) - (x 0 - x 2) := by abel
      _ = _ := by rw [id3 F hhp hwall]; module
  rw [h]; unfold chi
  simp only [inner_add_left, real_inner_smul_left, real_inner_comm (x 6 - x 2) (Wv x),
    real_inner_comm (x 6 - x 2) (x 0 - x 2)]
  rw [hWE' F]; ring

theorem x40_eq (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x) :
    x 4 - x 0 = F4 x • Wv x + (K4 x - L4 x + 1) • (x 6 - x 2) + (L4 x - 1) • (x 0 - x 2) := by
  have h06 : x 0 - x 6 = (x 0 - x 2) - (x 6 - x 2) := by abel
  calc x 4 - x 0 = (x 4 - x 6) - (x 0 - x 6) := by abel
    _ = _ := by rw [id4 F hO hR, h06]; module

theorem A4_eq (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x) :
    ⟪x 4 - x 0, Wv x⟫ = F4 x * ⟪Wv x, Wv x⟫ + (1 - L4 x) * dlt x := by
  rw [x40_eq F hO hR]; unfold dlt
  simp only [inner_add_left, real_inner_smul_left]
  rw [hWE' F]; ring

theorem mu_eq (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x) :
    ⟪x 4 - x 0, x 6 - x 2⟫ = K4 x * ⟪x 6 - x 2, x 6 - x 2⟫ + (1 - L4 x) * (⟪x 6 - x 2, x 6 - x 2⟫ - chi x) := by
  rw [x40_eq F hO hR]; unfold chi
  simp only [inner_add_left, real_inner_smul_left, real_inner_comm (x 6 - x 2) (x 0 - x 2)]
  rw [hWE F]; ring

/-! ## signs of the coefficients -/

theorem F5_pos (F : S0xFac 9 s0x_S24 x) (hhp : 0 < hh x) : 0 < F5 x := by
  have T := Minimality.T24.M4.type24OfFac F
  exact div_pos (T.X6_pos (v := 5) (by decide)) hhp

theorem F4_pos (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x) (hC : CbarIn x) :
    0 < F4 x := by
  have T := Minimality.T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (by decide)
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have e4 := Minimality.T24.M4.eq4 F
  have hl : 0 < omega4 x := hC.2.1
  have hm := mm_pos F hO hR
  have hhp := hh_pos F hO hR
  unfold F4
  apply div_pos _ (by linarith)
  nlinarith [mul_pos hl hb]

/-! ## facet values on the edge vectors -/

theorem nE0 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 0, x 6 - x 2⟫ < 0 := by
  rw [F.inner_sub, F.zero 0 2 (by decide)]; linarith [F.neg 0 6 (by decide)]
theorem nE1 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 1, x 6 - x 2⟫ := by
  rw [F.inner_sub, F.zero 1 6 (by decide)]; linarith [F.neg 1 2 (by decide)]
theorem nE5 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 5, x 6 - x 2⟫ = 0 := by
  rw [F.inner_sub, F.zero 5 6 (by decide), F.zero 5 2 (by decide)]; ring
theorem nE6 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 6, x 6 - x 2⟫ < 0 := by
  rw [F.inner_sub, F.zero 6 2 (by decide)]; linarith [F.neg 6 6 (by decide)]
theorem nE8 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 8, x 6 - x 2⟫ := by
  rw [F.inner_sub, F.zero 8 6 (by decide)]; linarith [F.neg 8 2 (by decide)]

theorem nU1 (F : S0xFac 9 s0x_S24 x) (hq : oblX2 x 3 ≤ 1) : 0 ≤ ⟪F.N 1, x 3 - x 2⟫ := by
  rw [U36.n1_eq]; exact mul_nonneg (by linarith) (by linarith [F.neg 1 2 (by decide)])
theorem nU6 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 6, x 3 - x 2⟫ = 0 := by
  rw [F.inner_sub, F.zero 6 3 (by decide), F.zero 6 2 (by decide)]; ring
theorem nU7 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 7, x 3 - x 2⟫ = 0 := by
  rw [F.inner_sub, F.zero 7 3 (by decide), F.zero 7 2 (by decide)]; ring

theorem nW_eq (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, Wv x⟫ = ⟪F.N t, x 3 - x 2⟫ - lam x * ⟪F.N t, x 6 - x 2⟫ := by
  unfold Wv; rw [inner_sub_right, real_inner_smul_right]

theorem nW_V (F : S0xFac 9 s0x_S24 x) (t : Fin 9) : ⟪F.N t, Wv x⟫ = -⟪F.N t, Tie236.Vv x⟫ := by
  rw [Vv_eq_neg, inner_neg_right, neg_neg]

theorem n7_A (F : S0xFac 9 s0x_S24 x) : ⟪F.N 7, x 0 - x 1⟫ = omega3 x * F.f 7 (x 1) := by
  have T := Minimality.T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (by decide)
  have e := lcFval F 7 3
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e
  have e3 := hw3 F
  rw [F.inner_sub]
  apply mul_left_cancel₀ hp.ne'
  linear_combination (-1 : ℝ) * e - F.f 7 (x 1) * e3

theorem n7_negA (F : S0xFac 9 s0x_S24 x) (hw : 0 < omega3 x) : 0 < ⟪F.N 7, x 1 - x 0⟫ := by
  have : x 1 - x 0 = -(x 0 - x 1) := by abel
  rw [this, inner_neg_right, n7_A F]
  have := mul_neg_of_pos_of_neg hw (F.neg 7 1 (by decide))
  linarith

theorem n2_a2 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 2, x 0 - x 2⟫ = 0 := by
  rw [F.inner_sub, F.zero 2 0 (by decide), F.zero 2 2 (by decide)]; ring

theorem n2_negA (F : S0xFac 9 s0x_S24 x) : ⟪F.N 2, x 1 - x 0⟫ < 0 := by
  rw [F.inner_sub, F.zero 2 0 (by decide)]; linarith [F.neg 2 1 (by decide)]

theorem n4_negA (F : S0xFac 9 s0x_S24 x) : ⟪F.N 4, x 1 - x 0⟫ < 0 := by
  rw [F.inner_sub, F.zero 4 0 (by decide)]; linarith [F.neg 4 1 (by decide)]

/-! ## the closer `(V, x1 - x0, 0)` for `N2 = N4 = 0`, `O > P` -/

def c2360 : ZMod 4 → Fin 7 := ![2, 3, 6, 0]
theorem c2360_inj : Function.Injective c2360 := by decide

theorem closer_V_negA (F : S0xFac 9 s0x_S24 x) (hS : U36g.Sig6 F) (hw : 0 < omega3 x)
    (h2 : ⟪F.N 2, Tie236.Vv x⟫ = 0) (h4 : ⟪F.N 4, Tie236.Vv x⟫ = 0)
    (hPO : ⟪x 2, Tie236.Vv x⟫ < ⟪x 0, Tie236.Vv x⟫) : Gen.LexAny F := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have e26 : ⟪x 2, Tie236.Vv x⟫ = ⟪x 6, Tie236.Vv x⟫ := footVec_tie (hx.ne (by decide))
  have hz3 := Tie236.z3_lt F hS
  obtain ⟨s0, s1, s5, s3, s6, s8⟩ := hS
  have hcyc : S0xCycUD s0x_S24 c2360 {0, 1, 5, 7} {2, 3, 4, 6, 8} := by decide +kernel
  have n7a := n7_negA F hw
  have hU : ∀ t ∈ ({0, 1, 5, 7} : Finset (Fin 9)),
      LexPos3 ⟪F.N t, Tie236.Vv x⟫ ⟪F.N t, x 1 - x 0⟫ ⟪F.N t, (0 : ℝ³)⟫ := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact lp_pos s0
    · exact lp_pos s1
    · exact lp_pos s5
    · exact lp_tie (Tie236.n7_V F) n7a
  have hD : ∀ t ∈ ({2, 3, 4, 6, 8} : Finset (Fin 9)),
      LexPos3 (-⟪F.N t, Tie236.Vv x⟫) (-⟪F.N t, x 1 - x 0⟫) (-⟪F.N t, (0 : ℝ³)⟫) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact lp_tie (by rw [h2]; simp) (by linarith [n2_negA F])
    · exact lp_neg s3
    · exact lp_tie (by rw [h4]; simp) (by linarith [n4_negA F])
    · exact lp_neg s6
    · exact lp_neg s8
  exact gen_closer F c2360 (by norm_num) c2360_inj _ _ hcyc _ _ _ hU hD [(1, 0), (1, 2), (0, 3), (2, 3)]
    (by intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact ll_of_lt hz3
        · exact ll_of_lt (show ⟪x 3, Tie236.Vv x⟫ < ⟪x 6, Tie236.Vv x⟫ by rw [← e26]; exact hz3)
        · exact ll_of_lt hPO
        · exact ll_of_lt (show ⟪x 6, Tie236.Vv x⟫ < ⟪x 0, Tie236.Vv x⟫ by rw [← e26]; exact hPO)) (by decide)

/-! ## signs of `n_t(W)` -/

theorem nW0 (F : S0xFac 9 s0x_S24 x) (hS : U36g.Sig6 F) : ⟪F.N 0, Wv x⟫ < 0 := by
  rw [nW_V]; linarith [hS.1]
theorem nW1 (F : S0xFac 9 s0x_S24 x) (hS : U36g.Sig6 F) : ⟪F.N 1, Wv x⟫ < 0 := by
  rw [nW_V]; linarith [hS.2.1]
theorem nW5 (F : S0xFac 9 s0x_S24 x) (hS : U36g.Sig6 F) : ⟪F.N 5, Wv x⟫ < 0 := by
  rw [nW_V]; linarith [hS.2.2.1]
theorem nW3 (F : S0xFac 9 s0x_S24 x) (hS : U36g.Sig6 F) : 0 < ⟪F.N 3, Wv x⟫ := by
  rw [nW_V]; linarith [hS.2.2.2.1]
theorem nW6 (F : S0xFac 9 s0x_S24 x) (hS : U36g.Sig6 F) : 0 < ⟪F.N 6, Wv x⟫ := by
  rw [nW_V]; linarith [hS.2.2.2.2.1]
theorem nW8 (F : S0xFac 9 s0x_S24 x) (hS : U36g.Sig6 F) : 0 < ⟪F.N 8, Wv x⟫ := by
  rw [nW_V]; linarith [hS.2.2.2.2.2]
theorem nW7 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 7, Wv x⟫ = 0 := by
  rw [nW_V, Tie236.n7_V F]; simp
theorem nW2 (F : S0xFac 9 s0x_S24 x) (h2 : ⟪F.N 2, Tie236.Vv x⟫ = 0) : ⟪F.N 2, Wv x⟫ = 0 := by
  rw [nW_V, h2]; simp
theorem nW4_le (F : S0xFac 9 s0x_S24 x) (h4 : 0 ≤ ⟪F.N 4, Tie236.Vv x⟫) : ⟪F.N 4, Wv x⟫ ≤ 0 := by
  rw [nW_V]; linarith
theorem nW4_lt (F : S0xFac 9 s0x_S24 x) (h4 : 0 < ⟪F.N 4, Tie236.Vv x⟫) : ⟪F.N 4, Wv x⟫ < 0 := by
  rw [nW_V]; linarith

/-! ## Gram expansion in the frame `W, E, a2` -/

theorem gram5 (W E a : ℝ³) (Q D δ χ : ℝ) (hQ : ⟪W, W⟫ = Q) (hD : ⟪E, E⟫ = D) (hWE : ⟪W, E⟫ = 0)
    (haW : ⟪a, W⟫ = -δ) (haE : ⟪E, a⟫ = χ) (α β γ α' β' : ℝ) :
    ⟪α • W + β • E + γ • a, α' • W + β' • E⟫ = α * α' * Q + β * β' * D + γ * (α' * (-δ) + β' * χ) := by
  have h1 : ⟪E, W⟫ = 0 := by rw [real_inner_comm]; exact hWE
  have h2 : ⟪W, a⟫ = -δ := by rw [real_inner_comm]; exact haW
  have h3 : ⟪a, E⟫ = χ := by rw [real_inner_comm]; exact haE
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hQ, hD, hWE,
    h1, haW, h3]
  ring

theorem haW (x : Fin 7 → ℝ³) : ⟪x 0 - x 2, Wv x⟫ = -dlt x := by unfold dlt; ring
theorem haE (x : Fin 7 → ℝ³) : ⟪x 6 - x 2, x 0 - x 2⟫ = chi x := rfl

/-! ## sign facts on the coefficients -/

theorem n3_id3 (F : S0xFac 9 s0x_S24 x) (hhp : 0 < hh x) (hwall : oblX0 x 3 + mm x = omega5 x * hh x) :
    F5 x * ⟪F.N 3, Wv x⟫ = (1 - L5 x) * (-F.f 3 (x 2)) := by
  have h := congrArg (fun y => ⟪F.N 3, y⟫) (id3 F hhp hwall)
  simp only [inner_add_right, real_inner_smul_right] at h
  rw [F.inner_sub 3 5 2, F.inner_sub 3 0 2, F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at h
  linear_combination (-1 : ℝ) * h

theorem n3_id4 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x) :
    F4 x * ⟪F.N 3, Wv x⟫ + K4 x * ⟪F.N 3, x 6 - x 2⟫ = (1 - L4 x) * (-F.f 3 (x 6)) := by
  have h := congrArg (fun y => ⟪F.N 3, y⟫) (id4 F hO hR)
  simp only [inner_add_right, real_inner_smul_right] at h
  rw [F.inner_sub 3 4 6, F.inner_sub 3 0 6, F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at h
  linear_combination (-1 : ℝ) * h

theorem n3_split (F : S0xFac 9 s0x_S24 x) :
    -F.f 3 (x 2) = -F.f 3 (x 6) + ⟪F.N 3, x 6 - x 2⟫ := by
  rw [F.inner_sub]; ring

theorem n3W_a (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 3, Wv x⟫ = -F.f 3 (x 2) - lam x * ⟪F.N 3, x 6 - x 2⟫ := by
  rw [nW_eq, F.inner_sub 3 3 2, F.zero 3 3 (by decide)]; ring

theorem B5_pos (F : S0xFac 9 s0x_S24 x) (hS : U36g.Sig6 F) (hhp : 0 < hh x)
    (hwall : oblX0 x 3 + mm x = omega5 x * hh x) : 0 < 1 - L5 x := by
  have h := n3_id3 F hhp hwall
  have hk : 0 < -F.f 3 (x 2) := by linarith [F.neg 3 2 (by decide)]
  have hF := F5_pos F hhp
  have n3 := nW3 F hS
  by_contra hn; push Not at hn
  nlinarith [mul_pos hF n3, mul_nonneg hk.le (by linarith : 0 ≤ L5 x - 1)]

theorem L5_pos (F : S0xFac 9 s0x_S24 x) (hhp : 0 < hh x) (hwall : oblX0 x 3 + mm x = omega5 x * hh x) :
    0 < L5 x := by
  have h := congrArg (fun y => ⟪F.N 7, y⟫) (id3 F hhp hwall)
  simp only [inner_add_right, real_inner_smul_right] at h
  rw [F.inner_sub 7 5 2, F.inner_sub 7 0 2, F.zero 7 2 (by decide), nW7 F] at h
  have a := F.neg 7 5 (by decide)
  have b := F.neg 7 0 (by decide)
  by_contra hn; push Not at hn
  nlinarith [mul_nonneg_of_nonpos_of_nonpos hn b.le]

theorem L4_pos (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x) : 0 < L4 x := by
  have h := congrArg (fun y => ⟪F.N 7, y⟫) (id4 F hO hR)
  simp only [inner_add_right, real_inner_smul_right] at h
  rw [F.inner_sub 7 4 6, F.inner_sub 7 0 6, F.zero 7 6 (by decide), nW7 F, Tie236.n7_E F] at h
  have a := F.neg 7 4 (by decide)
  have b := F.neg 7 0 (by decide)
  by_contra hn; push Not at hn
  nlinarith [mul_nonneg_of_nonpos_of_nonpos hn b.le]

theorem K4_nonneg (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x) (hC : CbarIn x)
    (h4 : 0 ≤ ⟪F.N 4, Tie236.Vv x⟫) : 0 ≤ K4 x := by
  have h := congrArg (fun y => ⟪F.N 4, y⟫) (id4 F hO hR)
  simp only [inner_add_right, real_inner_smul_right] at h
  rw [F.inner_sub 4 4 6, F.inner_sub 4 0 6, F.zero 4 4 (by decide), F.zero 4 6 (by decide),
    F.zero 4 0 (by decide)] at h
  have hF := F4_pos F hO hR hC
  have e := Tie236.n4_E F
  have w := nW4_le F h4
  by_contra hn; push Not at hn
  nlinarith [mul_nonneg hF.le (neg_nonneg.2 w), mul_neg_of_neg_of_pos hn e]

theorem B4K4_pos (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x)
    (h2 : ⟪F.N 2, Tie236.Vv x⟫ = 0) : 0 < 1 - L4 x + K4 x := by
  have h := congrArg (fun y => ⟪F.N 2, y⟫) (id4 F hO hR)
  simp only [inner_add_right, real_inner_smul_right] at h
  rw [F.inner_sub 2 4 6, F.inner_sub 2 0 6, F.inner_sub 2 6 2, F.zero 2 0 (by decide),
    F.zero 2 2 (by decide), nW2 F h2] at h
  have a := F.neg 2 4 (by decide)
  have b := F.neg 2 6 (by decide)
  by_contra hn; push Not at hn
  nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : 1 - L4 x + K4 x ≤ 0) b.le]

theorem n3E_split (F : S0xFac 9 s0x_S24 x) :
    -F.f 3 (x 6) > 0 := by linarith [F.neg 3 6 (by decide)]

/-! ## the physical numbers -/

theorem P5_eq (F : S0xFac 9 s0x_S24 x) (hhp : 0 < hh x) (hwall : oblX0 x 3 + mm x = omega5 x * hh x) :
    ⟪x 5 - x 0, x 3 - x 2⟫ =
      F5 x * ⟪Wv x, Wv x⟫ + (1 - L5 x) * dlt x - lam x * ((1 - L5 x) * chi x) := by
  have h1 : x 5 - x 0 = F5 x • Wv x + (0 : ℝ) • (x 6 - x 2) + (L5 x - 1) • (x 0 - x 2) := by
    calc x 5 - x 0 = (x 5 - x 2) - (x 0 - x 2) := by abel
      _ = _ := by rw [id3 F hhp hwall]; module
  have h2 : x 3 - x 2 = (1 : ℝ) • Wv x + lam x • (x 6 - x 2) := by unfold Wv; module
  rw [h1, h2, gram5 (Wv x) (x 6 - x 2) (x 0 - x 2) _ _ _ _ rfl rfl (hWE F) (haW x) (haE x)]
  ring

theorem G5_eq (F : S0xFac 9 s0x_S24 x) (hhp : 0 < hh x) (hwall : oblX0 x 3 + mm x = omega5 x * hh x) :
    ⟪x 3 - x 5, x 3 - x 2⟫ = (1 - F5 x) * ⟪Wv x, Wv x⟫ + lam x ^ 2 * ⟪x 6 - x 2, x 6 - x 2⟫ -
      L5 x * (lam x * chi x - dlt x) := by
  have h1 : x 3 - x 5 = (1 - F5 x) • Wv x + lam x • (x 6 - x 2) + (-L5 x) • (x 0 - x 2) := by
    calc x 3 - x 5 = (x 3 - x 2) - (x 5 - x 2) := by abel
      _ = _ := by rw [id3 F hhp hwall]; unfold Wv; module
  have h2 : x 3 - x 2 = (1 : ℝ) • Wv x + lam x • (x 6 - x 2) := by unfold Wv; module
  rw [h1, h2, gram5 (Wv x) (x 6 - x 2) (x 0 - x 2) _ _ _ _ rfl rfl (hWE F) (haW x) (haE x)]
  ring

theorem P4_eq (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x) :
    ⟪x 4 - x 0, x 3 - x 6⟫ = F4 x * ⟪Wv x, Wv x⟫ + (1 - L4 x) * dlt x -
      (1 - lam x) * (K4 x * ⟪x 6 - x 2, x 6 - x 2⟫ + (1 - L4 x) * (⟪x 6 - x 2, x 6 - x 2⟫ - chi x)) := by
  have h2 : x 3 - x 6 = (1 : ℝ) • Wv x + (lam x - 1) • (x 6 - x 2) := by unfold Wv; module
  rw [x40_eq F hO hR, h2, gram5 (Wv x) (x 6 - x 2) (x 0 - x 2) _ _ _ _ rfl rfl (hWE F) (haW x) (haE x)]
  ring

theorem G4_eq (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x) :
    ⟪x 3 - x 4, x 3 - x 6⟫ = (1 - F4 x) * ⟪Wv x, Wv x⟫ + (1 - lam x) ^ 2 * ⟪x 6 - x 2, x 6 - x 2⟫ +
      K4 x * (1 - lam x) * ⟪x 6 - x 2, x 6 - x 2⟫ -
      L4 x * ((1 - lam x) * (⟪x 6 - x 2, x 6 - x 2⟫ - chi x) - dlt x) := by
  have h1 : x 3 - x 4 = (1 - F4 x) • Wv x + (lam x - 1 - K4 x + L4 x) • (x 6 - x 2) + (-L4 x) • (x 0 - x 2) := by
    calc x 3 - x 4 = (x 3 - x 6) - (x 4 - x 6) := by abel
      _ = _ := by
        rw [id4 F hO hR, show x 3 - x 6 = (1 : ℝ) • Wv x + (lam x - 1) • (x 6 - x 2) by unfold Wv; module,
          show x 0 - x 6 = (x 0 - x 2) - (x 6 - x 2) by abel]
        module
  have h2 : x 3 - x 6 = (1 : ℝ) • Wv x + (lam x - 1) • (x 6 - x 2) := by unfold Wv; module
  rw [h1, h2, gram5 (Wv x) (x 6 - x 2) (x 0 - x 2) _ _ _ _ rfl rfl (hWE F) (haW x) (haE x)]
  ring
theorem parseval3 {W E N : ℝ³} (hW : 0 < ⟪W, W⟫) (hE : 0 < ⟪E, E⟫) (hN : 0 < ⟪N, N⟫)
    (hWE : ⟪W, E⟫ = 0) (hWN : ⟪W, N⟫ = 0) (hEN : ⟪E, N⟫ = 0) (y z : ℝ³) :
    ⟪y, z⟫ = ⟪y, W⟫ * ⟪z, W⟫ / ⟪W, W⟫ + ⟪y, E⟫ * ⟪z, E⟫ / ⟪E, E⟫ + ⟪y, N⟫ * ⟪z, N⟫ / ⟪N, N⟫ := by
  have hW' : 0 < ‖W‖ := by
    rw [real_inner_self_eq_norm_sq] at hW; exact lt_of_le_of_ne (norm_nonneg _) (fun h => by simp [← h] at hW)
  have hE' : 0 < ‖E‖ := by
    rw [real_inner_self_eq_norm_sq] at hE; exact lt_of_le_of_ne (norm_nonneg _) (fun h => by simp [← h] at hE)
  have hN' : 0 < ‖N‖ := by
    rw [real_inner_self_eq_norm_sq] at hN; exact lt_of_le_of_ne (norm_nonneg _) (fun h => by simp [← h] at hN)
  set v : Fin 3 → ℝ³ := ![‖W‖⁻¹ • W, ‖E‖⁻¹ • E, ‖N‖⁻¹ • N] with hv
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    have hE0 : ⟪E, W⟫ = 0 := by rw [real_inner_comm]; exact hWE
    have hN0 : ⟪N, W⟫ = 0 := by rw [real_inner_comm]; exact hWN
    have hN1 : ⟪N, E⟫ = 0 := by rw [real_inner_comm]; exact hEN
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hv, inner_smul_left, inner_smul_right, hWE, hWN, hEN, hE0, hN0, hN1,
        real_inner_self_eq_norm_sq] <;> (left; rw [norm_smul]; simp [hW'.ne', hE'.ne', hN'.ne'])
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (ι := Fin 3) (v := v) (s := Set.univ) (by simp)
    (hon.comp _ Subtype.val_injective)
  have key := b.sum_inner_mul_inner y z
  rw [Fin.sum_univ_three, hb 0 trivial, hb 1 trivial, hb 2 trivial] at key
  rw [← key]
  simp only [hv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq]
  simp only [conj_trivial, real_inner_comm W z, real_inner_comm E z, real_inner_comm N z]
  field_simp

theorem n2N7_nonpos {W E N y P : ℝ³} (hW : 0 < ⟪W, W⟫) (hE : 0 < ⟪E, E⟫) (hN : 0 < ⟪N, N⟫)
    (hWE : ⟪W, E⟫ = 0) (hWN : ⟪W, N⟫ = 0) (hEN : ⟪E, N⟫ = 0)
    (hPy : ⟪P, y⟫ = 0) (hPW : ⟪P, W⟫ = 0) (hPE : ⟪P, E⟫ < 0) (hyE : 0 ≤ ⟪y, E⟫)
    (hyN : ⟪y, N⟫ < 0) : ⟪P, N⟫ ≤ 0 := by
  have h := parseval3 hW hE hN hWE hWN hEN P y
  rw [hPy, hPW] at h
  by_contra hc
  push Not at hc
  have h1 : ⟪P, E⟫ * ⟪y, E⟫ / ⟪E, E⟫ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hPE.le hyE) hE.le
  have h2 : ⟪P, N⟫ * ⟪y, N⟫ / ⟪N, N⟫ < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc hyN) hN
  simp only [zero_mul, zero_div, zero_add] at h
  linarith


theorem n2N7_neg {W E N y P : ℝ³} (hW : 0 < ⟪W, W⟫) (hE : 0 < ⟪E, E⟫) (hN : 0 < ⟪N, N⟫)
    (hWE : ⟪W, E⟫ = 0) (hWN : ⟪W, N⟫ = 0) (hEN : ⟪E, N⟫ = 0)
    (hPy : ⟪P, y⟫ = 0) (hPW : ⟪P, W⟫ = 0) (hPE : ⟪P, E⟫ < 0) (hyE : 0 < ⟪y, E⟫)
    (hyN : ⟪y, N⟫ < 0) : ⟪P, N⟫ < 0 := by
  have h := parseval3 hW hE hN hWE hWN hEN P y
  rw [hPy, hPW] at h
  by_contra hc
  push Not at hc
  have h1 : ⟪P, E⟫ * ⟪y, E⟫ / ⟪E, E⟫ < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hPE hyE) hE
  have h2 : ⟪P, N⟫ * ⟪y, N⟫ / ⟪N, N⟫ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc hyN.le) hN.le
  simp only [zero_mul, zero_div, zero_add] at h
  linarith

theorem ll_tie3 {b d e : ℝ³} {v w : Fin 7} (h0 : ⟪x v, b⟫ = ⟪x w, b⟫) (h1 : ⟪x v, d⟫ = ⟪x w, d⟫)
    (h2 : ⟪x v, e⟫ < ⟪x w, e⟫) : LL x b d e v w :=
  Or.inr ⟨by simpa [sub_eq_zero] using h0.symm, Or.inr ⟨by simpa [sub_eq_zero] using h1.symm,
    by simpa using h2⟩⟩

theorem lp_tie_le {a b c : ℝ} (h : a = 0) (h1 : 0 ≤ b) (h2 : b = 0 → 0 < c) : LexPos3 a b c := by
  rcases h1.lt_or_eq with h1 | h1
  · exact lp_tie h h1
  · exact lp_tie2 h h1.symm (h2 h1.symm)

theorem x7_lt (F : S0xFac 9 s0x_S24 x) {v : Fin 7} (hv : v ∉ s0x_S24 7) :
    ⟪x v, F.N 7⟫ < ⟪x 2, F.N 7⟫ := by
  have h := F.inner_sub 7 v 2
  rw [F.zero 7 2 (by decide), inner_sub_right] at h
  have := F.neg 7 v hv
  linarith [real_inner_comm (x v) (F.N 7), real_inner_comm (x 2) (F.N 7)]

theorem x7_eq (F : S0xFac 9 s0x_S24 x) {v : Fin 7} (hv : v ∈ s0x_S24 7) :
    ⟪x v, F.N 7⟫ = ⟪x 2, F.N 7⟫ := by
  have h := F.inner_sub 7 v 2
  rw [F.zero 7 2 (by decide), F.zero 7 v hv, inner_sub_right] at h
  linarith [real_inner_comm (x v) (F.N 7), real_inner_comm (x 2) (F.N 7)]

theorem dlt_V (x : Fin 7 → ℝ³) : dlt x = ⟪x 0, Tie236.Vv x⟫ - ⟪x 2, Tie236.Vv x⟫ := by
  rw [dlt, Vv_eq_neg, inner_sub_left, inner_neg_right, inner_neg_right]; ring

theorem zW (x : Fin 7 → ℝ³) (i : Fin 7) : ⟪x i, Wv x⟫ = -⟪x i, Tie236.Vv x⟫ := by
  rw [Vv_eq_neg, inner_neg_right, neg_neg]

theorem n7N7_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 7, F.N 7⟫ := by
  have := Tie236.n7_pos F; rw [inner_neg_right, neg_neg] at this; exact this

/-! ## the ambient hypotheses -/

structure WallH (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop where
  hO : OB1 x
  hR : LC126Red.HoleRows x
  hC : CbarIn x
  hq : oblX2 x 3 ≤ 1
  hr : oblX6 x 3 ≤ 1
  h2 : ⟪F.N 2, Tie236.Vv x⟫ = 0
  h4 : 0 ≤ ⟪F.N 4, Tie236.Vv x⟫

variable {F : S0xFac 9 s0x_S24 x}

theorem WallH.hS (H : WallH x F) : U36g.Sig6 F := Wire60.sig6_V236_le F H.hO H.hR H.hq H.hr
theorem WallH.hhp (H : WallH x F) : 0 < hh x := hh_pos F H.hO H.hR
theorem WallH.hwall (H : WallH x F) : oblX0 x 3 + mm x = omega5 x * hh x := wall2_eq F H.h2
theorem WallH.lamp (H : WallH x F) : 0 < lam x := lam_pos F H.hO H.hR H.hq
theorem WallH.lam1 (H : WallH x F) : lam x < 1 := lam_lt_one F H.hO H.hR H.hr
theorem WallH.Qp (H : WallH x F) : 0 < ⟪Wv x, Wv x⟫ := Q_pos F H.hS

theorem n2N7_le (H : WallH x F) (hχ : 0 ≤ chi x) : ⟪F.N 2, F.N 7⟫ ≤ 0 := by
  refine n2N7_nonpos (W := Wv x) (E := x 6 - x 2) (N := F.N 7) (y := x 0 - x 2) (P := F.N 2)
    H.Qp (D_pos F) (n7N7_pos F) (hWE F) (by rw [real_inner_comm]; exact nW7 F)
    (by rw [real_inner_comm]; exact Tie236.n7_E F) (n2_a2 F) (nW2 F H.h2) (Tie236.n2_E F) ?_ ?_
  · rw [real_inner_comm]; exact hχ
  · rw [real_inner_comm, F.inner_sub 7 0 2, F.zero 7 2 (by decide)]; linarith [F.neg 7 0 (by decide)]

theorem n2N7_lt (H : WallH x F) (hχ : 0 < chi x) : ⟪F.N 2, F.N 7⟫ < 0 := by
  refine n2N7_neg (W := Wv x) (E := x 6 - x 2) (N := F.N 7) (y := x 0 - x 2) (P := F.N 2)
    H.Qp (D_pos F) (n7N7_pos F) (hWE F) (by rw [real_inner_comm]; exact nW7 F)
    (by rw [real_inner_comm]; exact Tie236.n7_E F) (n2_a2 F) (nW2 F H.h2) (Tie236.n2_E F) ?_ ?_
  · rw [real_inner_comm]; exact hχ
  · rw [real_inner_comm, F.inner_sub 7 0 2, F.zero 7 2 (by decide)]; linarith [F.neg 7 0 (by decide)]

/-! ## the closers `(W, N7, +-E)` -/

theorem hcycW : S0xCycUD s0x_S24 Tie236.c5 {3, 6, 7, 8} {0, 1, 2, 4, 5} := by decide +kernel

theorem facetsW (H : WallH x F) (e : ℝ³) (h2 : LexPos3 (-⟪F.N 2, Wv x⟫) (-⟪F.N 2, F.N 7⟫) (-⟪F.N 2, e⟫))
    (h4 : ⟪F.N 4, Tie236.Vv x⟫ ≠ 0) :
    (∀ t ∈ ({3, 6, 7, 8} : Finset (Fin 9)), LexPos3 ⟪F.N t, Wv x⟫ ⟪F.N t, F.N 7⟫ ⟪F.N t, e⟫) ∧
    (∀ t ∈ ({0, 1, 2, 4, 5} : Finset (Fin 9)),
      LexPos3 (-⟪F.N t, Wv x⟫) (-⟪F.N t, F.N 7⟫) (-⟪F.N t, e⟫)) := by
  have hS := H.hS
  have h4' : ⟪F.N 4, Wv x⟫ < 0 := nW4_lt F (lt_of_le_of_ne H.h4 (Ne.symm h4))
  constructor
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact lp_pos (nW3 F hS)
    · exact lp_pos (nW6 F hS)
    · exact lp_tie (nW7 F) (n7N7_pos F)
    · exact lp_pos (nW8 F hS)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact lp_neg (nW0 F hS)
    · exact lp_neg (nW1 F hS)
    · exact h2
    · exact lp_neg h4'
    · exact lp_neg (nW5 F hS)

theorem closer_C2 (H : WallH x F) (h4s : 0 < ⟪F.N 4, Tie236.Vv x⟫) (hδ : 0 < dlt x) (hχ : 0 ≤ chi x)
    (hRP : ⟪x 4, Tie236.Vv x⟫ ≤ ⟪x 2, Tie236.Vv x⟫) (hSP : ⟪x 2, Tie236.Vv x⟫ ≤ ⟪x 5, Tie236.Vv x⟫) :
    Gen.LexAny F := by
  have hS := H.hS
  have hx := Minimality.H24.SAT.inj_of_fac F
  have e26 : ⟪x 2, Tie236.Vv x⟫ = ⟪x 6, Tie236.Vv x⟫ := footVec_tie (hx.ne (by decide))
  have A5 : 0 < ⟪x 5 - x 0, Wv x⟫ := by
    rw [A5_eq F H.hhp H.hwall]
    nlinarith [mul_pos (F5_pos F H.hhp) H.Qp, mul_pos (B5_pos F hS H.hhp H.hwall) hδ]
  rw [inner_sub_left] at A5
  have dV := dlt_V x
  have l05 : ⟪x 0, Wv x⟫ < ⟪x 5, Wv x⟫ := by linarith
  have l52 : ⟪x 5, Wv x⟫ ≤ ⟪x 2, Wv x⟫ := by rw [zW, zW]; linarith
  have l26 : ⟪x 2, Wv x⟫ = ⟪x 6, Wv x⟫ := by rw [zW, zW, e26]
  have n7e26 : ⟪x 2, F.N 7⟫ = ⟪x 6, F.N 7⟫ := (x7_eq F (v := 6) (by decide)).symm
  have hE : ⟪x 2, x 6 - x 2⟫ < ⟪x 6, x 6 - x 2⟫ := by
    have := D_pos F
    rw [inner_sub_left] at this; linarith
  have hn2 : LexPos3 (-⟪F.N 2, Wv x⟫) (-⟪F.N 2, F.N 7⟫) (-⟪F.N 2, x 6 - x 2⟫) :=
    lp_tie_le (by rw [nW2 F H.h2]; simp) (by linarith [n2N7_le H hχ])
      (fun _ => by linarith [Tie236.n2_E F])
  obtain ⟨hU, hD⟩ := facetsW H _ hn2 h4s.ne'
  have ll52 : LL x (Wv x) (F.N 7) (x 6 - x 2) 5 2 :=
    ll_of_le_tie l52 (x7_lt F (by decide))
  have ll26 : LL x (Wv x) (F.N 7) (x 6 - x 2) 2 6 := ll_tie3 l26 n7e26 hE
  have ll05 : LL x (Wv x) (F.N 7) (x 6 - x 2) 0 5 := ll_of_lt l05
  rcases hRP.lt_or_eq with hlt | heq
  · have ll64 : LL x (Wv x) (F.N 7) (x 6 - x 2) 6 4 := ll_of_lt (by rw [zW, zW]; linarith)
    exact gen_closer F Tie236.c5 (by norm_num) Tie236.c5_inj _ _ hcycW _ _ _ hU hD
      [(3, 4), (4, 0), (0, 1), (1, 2)]
      (by intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact ll05
          · exact ll52
          · exact ll26
          · exact ll64) (by decide)
  · have ll04 : LL x (Wv x) (F.N 7) (x 6 - x 2) 0 4 := ll_of_lt (by rw [zW, zW]; linarith)
    have ll46 : LL x (Wv x) (F.N 7) (x 6 - x 2) 4 6 :=
      ll_of_le_tie (by rw [zW, zW, ← e26, heq]) (by rw [← n7e26]; exact x7_lt F (by decide))
    exact gen_closer F Tie236.c5 (by norm_num) Tie236.c5_inj _ _ hcycW _ _ _ hU hD
      [(3, 4), (4, 0), (0, 1), (3, 2), (2, 1)]
      (by intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · exact ll05
          · exact ll52
          · exact ll26
          · exact ll04
          · exact ll46) (by decide)

theorem closer_C3 (H : WallH x F) (h4s : 0 < ⟪F.N 4, Tie236.Vv x⟫) (hδ : 0 < dlt x) (hχ : 0 < chi x)
    (hRP : ⟪x 4, Tie236.Vv x⟫ = ⟪x 2, Tie236.Vv x⟫) (hSP : ⟪x 5, Tie236.Vv x⟫ < ⟪x 2, Tie236.Vv x⟫) :
    Gen.LexAny F := by
  have hS := H.hS
  have hx := Minimality.H24.SAT.inj_of_fac F
  have e26 : ⟪x 2, Tie236.Vv x⟫ = ⟪x 6, Tie236.Vv x⟫ := footVec_tie (hx.ne (by decide))
  have dV := dlt_V x
  have l04 : ⟪x 0, Wv x⟫ < ⟪x 4, Wv x⟫ := by rw [zW, zW]; linarith
  have l46 : ⟪x 4, Wv x⟫ ≤ ⟪x 6, Wv x⟫ := by rw [zW, zW]; linarith
  have l62 : ⟪x 6, Wv x⟫ = ⟪x 2, Wv x⟫ := by rw [zW, zW, e26]
  have l25 : ⟪x 2, Wv x⟫ < ⟪x 5, Wv x⟫ := by rw [zW, zW]; linarith
  have n7e26 : ⟪x 6, F.N 7⟫ = ⟪x 2, F.N 7⟫ := x7_eq F (v := 6) (by decide)
  have hE : ⟪x 6, x 2 - x 6⟫ < ⟪x 2, x 2 - x 6⟫ := by
    have := D_pos F
    have h' : ⟪x 2 - x 6, x 2 - x 6⟫ = ⟪x 6 - x 2, x 6 - x 2⟫ := by
      rw [show x 2 - x 6 = -(x 6 - x 2) by abel, inner_neg_left, inner_neg_right, neg_neg]
    rw [← h'] at this
    rw [inner_sub_left] at this; linarith
  have hn2 : LexPos3 (-⟪F.N 2, Wv x⟫) (-⟪F.N 2, F.N 7⟫) (-⟪F.N 2, x 2 - x 6⟫) :=
    lp_tie (by rw [nW2 F H.h2]; simp) (by linarith [n2N7_lt H hχ])
  obtain ⟨hU, hD⟩ := facetsW H _ hn2 h4s.ne'
  have ll04 : LL x (Wv x) (F.N 7) (x 2 - x 6) 0 4 := ll_of_lt l04
  have ll46 : LL x (Wv x) (F.N 7) (x 2 - x 6) 4 6 :=
    ll_of_le_tie l46 (by rw [n7e26]; exact x7_lt F (by decide))
  have ll62 : LL x (Wv x) (F.N 7) (x 2 - x 6) 6 2 := ll_tie3 l62 n7e26 hE
  have ll25 : LL x (Wv x) (F.N 7) (x 2 - x 6) 2 5 := ll_of_lt l25
  exact gen_closer F Tie236.c5 (by norm_num) Tie236.c5_inj _ _ hcycW _ _ _ hU hD
    [(3, 2), (2, 1), (1, 0), (0, 4)]
    (by intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact ll04
        · exact ll46
        · exact ll62
        · exact ll25) (by decide)

/-! ## facet values of `u = x3 - x2`, `u' = x3 - x6` -/

theorem phi4_2 (F : S0xFac 9 s0x_S24 x) : F.f 4 (x 2) = (1 + omega4 x) * F.f 4 (x 1) := by
  have T := Minimality.T24.M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have e4 := Minimality.T24.M4.eq4 F
  have h := lcFval F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at h
  apply mul_left_cancel₀ hb.ne'
  linear_combination (-1 : ℝ) * h + F.f 4 (x 1) * e4

theorem phi2_6 (F : S0xFac 9 s0x_S24 x) : F.f 2 (x 6) = (1 + omega5 x) * F.f 2 (x 1) := by
  have T := Minimality.T24.M4.type24OfFac F
  have hc : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have e5 := Minimality.T24.M4.eq5 F
  have h := lcFval F 2 5
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at h
  apply mul_left_cancel₀ hc.ne'
  linear_combination (-1 : ℝ) * h + F.f 2 (x 1) * e5

theorem nU4 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hq : oblX2 x 3 ≤ 1) : 0 < ⟪F.N 4, x 3 - x 2⟫ := by
  have T := Minimality.T24.M4.type24OfFac F
  have hr : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have hp : 0 < oblX0 x 3 := T.X0_pos (by decide)
  have e := lcFval F 4 3
  rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e
  rw [F.inner_sub, e, phi4_2 F]
  have f1 := F.neg 4 1 (by decide)
  have hl := hC.2.1
  nlinarith [mul_pos hp (neg_pos.2 f1), mul_pos hr (neg_pos.2 f1),
    mul_nonneg (sub_nonneg.2 hq) (mul_pos hl (neg_pos.2 f1)).le]

theorem nU'0 (F : S0xFac 9 s0x_S24 x) (hr : oblX6 x 3 ≤ 1) : 0 ≤ ⟪F.N 0, x 3 - x 6⟫ := by
  have e := lcFval F 0 3
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at e
  rw [F.inner_sub, e]
  nlinarith [mul_nonneg (sub_nonneg.2 hr) (neg_nonneg.2 (F.neg 0 6 (by decide)).le)]

theorem nU'2 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hr : oblX6 x 3 ≤ 1) : 0 < ⟪F.N 2, x 3 - x 6⟫ := by
  have T := Minimality.T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (by decide)
  have hq : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have e := lcFval F 2 3
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e
  rw [F.inner_sub, e, phi2_6 F]
  have f1 := F.neg 2 1 (by decide)
  have hv := hC.2.2.1
  nlinarith [mul_pos hp (neg_pos.2 f1), mul_pos hq (neg_pos.2 f1),
    mul_nonneg (sub_nonneg.2 hr) (mul_pos hv (neg_pos.2 f1)).le]

theorem nU'8 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 8, x 3 - x 6⟫ = 0 := by
  rw [F.inner_sub, F.zero 8 3 (by decide), F.zero 8 6 (by decide)]; ring

/-! ## edge closers -/

theorem closer_edge (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x) (hq : oblX2 x 3 ≤ 1)
    (hP : 0 < ⟪x 5 - x 0, x 3 - x 2⟫) (hG : 0 < ⟪x 3 - x 5, x 3 - x 2⟫) : Gen.LexAny F := by
  have h16 := WallU36.z6u_pos F hO hR hq
  rw [inner_sub_left] at hP hG h16
  exact U36.e23_lexAny F hq (by linarith) (by linarith) (by linarith)

theorem closer_edge_m (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x)
    (hr : oblX6 x 3 ≤ 1)
    (hP : 0 < ⟪x 4 - x 0, x 3 - x 6⟫) (hG : 0 < ⟪x 3 - x 4, x 3 - x 6⟫) : Gen.LexAny F :=
  Minimality.T24.Sym.lexAny_sym F
    (closer_edge (Minimality.T24.Sym.sym24 F) (Minimality.A20Mirror.ob1_comp_pi24 hO)
      (Minimality.A20Mirror.holeRows_comp_pi24 F hR)
      (by rw [Minimality.A20Mirror.oblX2_pi24_3]; exact hr) hP hG)

theorem z2u'_pos (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x) (hr : oblX6 x 3 ≤ 1) :
    0 < ⟪x 2 - x 1, x 3 - x 6⟫ := by
  have := WallU36.z6u_pos (Minimality.T24.Sym.sym24 F) (Minimality.A20Mirror.ob1_comp_pi24 hO)
    (Minimality.A20Mirror.holeRows_comp_pi24 F hR)
    (by rw [Minimality.A20Mirror.oblX2_pi24_3]; exact hr)
  exact this

theorem C6E_pos (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) : 0 < ⟪x 6 - x 1, x 6 - x 2⟫ := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h1 : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have e : x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) := by abel
  rw [e, inner_sub_right]
  have := hO.2.2
  rw [real_inner_comm] at this
  linarith

theorem C2E_neg (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) : ⟪x 2 - x 1, x 6 - x 2⟫ < 0 := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h1 : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have e : x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) := by abel
  rw [e, inner_sub_right]
  have := hO.2.2
  linarith

/-! ## the tilted views -/

def cT5 : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]
def cT4 : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
theorem cT5_inj : Function.Injective cT5 := by decide
theorem cT4_inj : Function.Injective cT4 := by decide
theorem hcycT5 : S0xCycUD s0x_S24 cT5 {1, 3, 4, 8} {0, 2, 5, 6, 7} := by decide +kernel
theorem hcycT4 : S0xCycUD s0x_S24 cT4 {0, 2, 3, 6} {1, 4, 5, 7, 8} := by decide +kernel

theorem n7negA' (H : WallH x F) : 0 < -⟪F.N 7, x 0 - x 1⟫ := by
  have := n7_negA F H.hC.1
  rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_right] at this
  exact this

theorem closer_T5 (H : WallH x F) {s t : ℝ} (hs : 0 < s)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ν A : ℝ)
    (hνe : ν = -⟪x 5 - x 0, x 6 - x 2⟫) (hAe : A = ⟪x 5 - x 0, Wv x⟫)
    (hν : 0 ≤ ν) (hA : 0 < A) (hP : 0 < A - lam x * ν)
    (hn3 : 0 < ⟪F.N 3, x 6 - x 2⟫) (hMT : 0 < ⟪x 4 - x 0, ν • Wv x + A • (x 6 - x 2)⟫) :
    Gen.LexAny F := by
  have hS := H.hS
  have hU2 : ν • Wv x + A • (x 6 - x 2) = ν • (x 3 - x 2) + (A - lam x * ν) • (x 6 - x 2) := by
    unfold Wv; module
  have f1 : ∀ t : Fin 9, ⟪F.N t, ν • Wv x + A • (x 6 - x 2)⟫ =
      ν * ⟪F.N t, Wv x⟫ + A * ⟪F.N t, x 6 - x 2⟫ := by
    intro t; simp only [inner_add_right, real_inner_smul_right]
  have f2 : ∀ t : Fin 9, ⟪F.N t, ν • Wv x + A • (x 6 - x 2)⟫ =
      ν * ⟪F.N t, x 3 - x 2⟫ + (A - lam x * ν) * ⟪F.N t, x 6 - x 2⟫ := by
    intro t; rw [hU2]; simp only [inner_add_right, real_inner_smul_right]
  have hU : ∀ t ∈ ({1, 3, 4, 8} : Finset (Fin 9)),
      LexPos3 ⟪F.N t, ν • Wv x + A • (x 6 - x 2)⟫ ⟪F.N t, Wv x⟫ ⟪F.N t, x 0 - x 1⟫ := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine lp_pos ?_
      rw [f2]; nlinarith [mul_nonneg hν (nU1 F H.hq), mul_pos hP (nE1 F)]
    · refine lp_pos ?_
      rw [f1]; nlinarith [mul_nonneg hν (nW3 F hS).le, mul_pos hA hn3]
    · refine lp_pos ?_
      rw [f2]; nlinarith [mul_nonneg hν (nU4 F H.hC H.hq).le, mul_pos hP (Tie236.n4_E F)]
    · refine lp_pos ?_
      rw [f1]; nlinarith [mul_nonneg hν (nW8 F hS).le, mul_pos hA (nE8 F)]
  have hD : ∀ t ∈ ({0, 2, 5, 6, 7} : Finset (Fin 9)),
      LexPos3 (-⟪F.N t, ν • Wv x + A • (x 6 - x 2)⟫) (-⟪F.N t, Wv x⟫) (-⟪F.N t, x 0 - x 1⟫) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · refine lp_neg ?_
      rw [f1]; nlinarith [mul_nonneg hν (neg_nonneg.2 (nW0 F hS).le), mul_pos hA (neg_pos.2 (nE0 F))]
    · refine lp_neg ?_
      rw [f1, nW2 F H.h2]; nlinarith [mul_pos hA (neg_pos.2 (Tie236.n2_E F))]
    · refine fd_of ?_ ?_
      · rw [f1, nE5 F]; nlinarith [mul_nonneg hν (neg_nonneg.2 (nW5 F hS).le)]
      · intro h0
        rw [f1, nE5 F] at h0
        have : ν = 0 := by
          by_contra hne
          have := mul_neg_of_pos_of_neg (lt_of_le_of_ne hν (Ne.symm hne)) (nW5 F hS)
          linarith
        exact (by simpa using nW5 F hS : ⟪F.N 5, Wv x⟫ < 0)
    · refine lp_neg ?_
      rw [f2, nU6 F]; nlinarith [mul_pos hP (neg_pos.2 (nE6 F))]
    · exact lp_tie2 (by rw [f1, nW7 F, Tie236.n7_E F]; ring) (by rw [nW7 F]; simp) (n7negA' H)
  have hz6 : 0 < ⟪x 6 - x 1, ν • Wv x + A • (x 6 - x 2)⟫ := by
    rw [hU2]; simp only [inner_add_right, real_inner_smul_right]
    nlinarith [mul_nonneg hν (WallU36.z6u_pos F H.hO H.hR H.hq).le, mul_pos hP (C6E_pos F H.hO)]
  have hz05 : ⟪x 5 - x 0, ν • Wv x + A • (x 6 - x 2)⟫ = 0 := by
    simp only [inner_add_right, real_inner_smul_right]
    rw [← hAe, show ⟪x 5 - x 0, x 6 - x 2⟫ = -ν by rw [hνe]; ring]; ring
  have hz53 : 0 < ⟪x 3 - x 5, ν • Wv x + A • (x 6 - x 2)⟫ := by
    have : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
      calc x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
        _ = _ := by rw [hx3]; module
    rw [this, inner_add_left, real_inner_smul_left, real_inner_smul_left, hz05]
    nlinarith [mul_pos hs hMT]
  have l16 : LL x (ν • Wv x + A • (x 6 - x 2)) (Wv x) (x 0 - x 1) 1 6 := by
    refine ll_of_lt ?_; rw [inner_sub_left] at hz6; linarith
  have l05 : LL x (ν • Wv x + A • (x 6 - x 2)) (Wv x) (x 0 - x 1) 0 5 := by
    refine ll_of_eq_lt ?_ ?_
    · rw [inner_sub_left] at hz05; linarith
    · rw [hAe] at hA; rw [inner_sub_left] at hA; linarith
  have l53 : LL x (ν • Wv x + A • (x 6 - x 2)) (Wv x) (x 0 - x 1) 5 3 := by
    refine ll_of_lt ?_; rw [inner_sub_left] at hz53; linarith
  exact gen_closer F cT5 (by norm_num) cT5_inj _ _ hcycT5 _ _ _ hU hD [(1, 2), (0, 4), (4, 3)]
    (by intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact l16
        · exact l05
        · exact l53) (by decide)

theorem closer_T4 (H : WallH x F) {s t : ℝ} (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (μ A : ℝ)
    (hμe : μ = ⟪x 4 - x 0, x 6 - x 2⟫) (hAe : A = ⟪x 4 - x 0, Wv x⟫)
    (hμ : 0 ≤ μ) (hA : 0 < A) (hP : 0 < A - (1 - lam x) * μ)
    (hn3 : ⟪F.N 3, x 6 - x 2⟫ < 0) (hNT : 0 < ⟪x 5 - x 0, μ • Wv x + (-A) • (x 6 - x 2)⟫) :
    Gen.LexAny F := by
  have hS := H.hS
  have hU2 : μ • Wv x + (-A) • (x 6 - x 2) =
      μ • (x 3 - x 6) + (-(A - (1 - lam x) * μ)) • (x 6 - x 2) := by
    unfold Wv; module
  have f1 : ∀ t : Fin 9, ⟪F.N t, μ • Wv x + (-A) • (x 6 - x 2)⟫ =
      μ * ⟪F.N t, Wv x⟫ + (-A) * ⟪F.N t, x 6 - x 2⟫ := by
    intro t; simp only [inner_add_right, real_inner_smul_right]
  have f2 : ∀ t : Fin 9, ⟪F.N t, μ • Wv x + (-A) • (x 6 - x 2)⟫ =
      μ * ⟪F.N t, x 3 - x 6⟫ + (-(A - (1 - lam x) * μ)) * ⟪F.N t, x 6 - x 2⟫ := by
    intro t; rw [hU2]; simp only [inner_add_right, real_inner_smul_right]
  have hU : ∀ t ∈ ({0, 2, 3, 6} : Finset (Fin 9)),
      LexPos3 ⟪F.N t, μ • Wv x + (-A) • (x 6 - x 2)⟫ ⟪F.N t, Wv x⟫ ⟪F.N t, x 0 - x 1⟫ := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine lp_pos ?_
      rw [f2]; nlinarith [mul_nonneg hμ (nU'0 F H.hr), mul_pos hP (neg_pos.2 (nE0 F))]
    · refine lp_pos ?_
      rw [f2]; nlinarith [mul_nonneg hμ (nU'2 F H.hC H.hr).le, mul_pos hP (neg_pos.2 (Tie236.n2_E F))]
    · refine lp_pos ?_
      rw [f1]; nlinarith [mul_nonneg hμ (nW3 F hS).le, mul_pos hA (neg_pos.2 hn3)]
    · refine lp_pos ?_
      rw [f1]; nlinarith [mul_nonneg hμ (nW6 F hS).le, mul_pos hA (neg_pos.2 (nE6 F))]
  have h4w := nW4_le F H.h4
  have hD : ∀ t ∈ ({1, 4, 5, 7, 8} : Finset (Fin 9)),
      LexPos3 (-⟪F.N t, μ • Wv x + (-A) • (x 6 - x 2)⟫) (-⟪F.N t, Wv x⟫) (-⟪F.N t, x 0 - x 1⟫) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · refine lp_neg ?_
      rw [f1]; nlinarith [mul_nonneg hμ (neg_nonneg.2 (nW1 F hS).le), mul_pos hA (nE1 F)]
    · refine lp_neg ?_
      rw [f1]; nlinarith [mul_nonneg hμ (neg_nonneg.2 h4w), mul_pos hA (Tie236.n4_E F)]
    · refine fd_of ?_ ?_
      · rw [f1, nE5 F]; nlinarith [mul_nonneg hμ (neg_nonneg.2 (nW5 F hS).le)]
      · intro h0
        exact nW5 F hS
    · exact lp_tie2 (by rw [f1, nW7 F, Tie236.n7_E F]; ring) (by rw [nW7 F]; simp) (n7negA' H)
    · refine lp_neg ?_
      rw [f2, nU'8 F]; nlinarith [mul_pos hP (nE8 F)]
  have hz2 : 0 < ⟪x 2 - x 1, μ • Wv x + (-A) • (x 6 - x 2)⟫ := by
    have hz2' := z2u'_pos F H.hO H.hR H.hr
    have hE := C2E_neg F H.hO
    rw [hU2]; simp only [inner_add_right, real_inner_smul_right]
    nlinarith [mul_nonneg hμ hz2'.le, mul_pos hP (neg_pos.2 hE)]
  have hz04 : ⟪x 4 - x 0, μ • Wv x + (-A) • (x 6 - x 2)⟫ = 0 := by
    simp only [inner_add_right, real_inner_smul_right]
    rw [← hAe, ← hμe]; ring
  have hz43 : 0 < ⟪x 3 - x 4, μ • Wv x + (-A) • (x 6 - x 2)⟫ := by
    have : x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
      calc x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) := by abel
        _ = _ := by rw [hx3]; module
    rw [this, inner_add_left, real_inner_smul_left, real_inner_smul_left, hz04]
    nlinarith [mul_pos ht hNT]
  have l12 : LL x (μ • Wv x + (-A) • (x 6 - x 2)) (Wv x) (x 0 - x 1) 1 2 := by
    refine ll_of_lt ?_; rw [inner_sub_left] at hz2; linarith
  have l04 : LL x (μ • Wv x + (-A) • (x 6 - x 2)) (Wv x) (x 0 - x 1) 0 4 := by
    refine ll_of_eq_lt ?_ ?_
    · rw [inner_sub_left] at hz04; linarith
    · rw [hAe] at hA; rw [inner_sub_left] at hA; linarith
  have l43 : LL x (μ • Wv x + (-A) • (x 6 - x 2)) (Wv x) (x 0 - x 1) 4 3 := by
    refine ll_of_lt ?_; rw [inner_sub_left] at hz43; linarith
  exact gen_closer F cT4 (by norm_num) cT4_inj _ _ hcycT4 _ _ _ hU hD [(1, 2), (0, 4), (4, 3)]
    (by intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact l12
        · exact l04
        · exact l43) (by decide)

/-! ## the algebra of (11), (7), and the case `mu < 0` -/

theorem core5 {F5 L5 Q D lam y : ℝ} (hL : 0 < L5) (hB : 0 < 1 - L5) (hFB : F5 ≤ 1 - L5)
    (hQ : 0 < Q) (hD : 0 < D) (hl : 0 < lam) (hP : 0 < F5 * Q - (1 - L5) * y)
    (hG : (1 - F5) * Q + lam ^ 2 * D - L5 * y ≤ 0) : False := by
  have hy : y < Q := by
    by_contra h; push Not at h
    nlinarith [mul_nonneg hB.le (sub_nonneg.2 h), mul_nonneg (sub_nonneg.2 hFB) hQ.le]
  nlinarith [mul_pos hL (sub_pos.2 hy), mul_nonneg (by linarith : 0 ≤ 1 - L5 - F5) hQ.le,
    mul_pos (pow_pos hl 2) hD]

theorem core4 {F4 L4 K4 Q D eta y : ℝ} (hF : 0 < F4) (hL : 0 < L4) (hFB : F4 ≤ 1 - L4) (hK : 0 ≤ K4)
    (hQ : 0 < Q) (hD : 0 < D) (he : 0 < eta) (hP : 0 < F4 * Q - K4 * eta * D - (1 - L4) * y)
    (hG : (1 - F4) * Q + eta ^ 2 * D + K4 * eta * D - L4 * y ≤ 0) : False := by
  have hB : 0 < 1 - L4 := by linarith
  have hy : y < Q := by
    by_contra h; push Not at h
    nlinarith [mul_nonneg hB.le (sub_nonneg.2 h), mul_nonneg (sub_nonneg.2 hFB) hQ.le,
      mul_nonneg (mul_nonneg hK he.le) hD.le]
  nlinarith [mul_pos hL (sub_pos.2 hy), mul_nonneg (by linarith : 0 ≤ 1 - L4 - F4) hQ.le,
    mul_pos (pow_pos he 2) hD, mul_nonneg (mul_nonneg hK he.le) hD.le]

theorem P5_simple (x : Fin 7 → ℝ³) :
    ⟪x 5 - x 0, x 3 - x 2⟫ = ⟪x 5 - x 0, Wv x⟫ - lam x * (-⟪x 5 - x 0, x 6 - x 2⟫) := by
  have : x 3 - x 2 = Wv x + lam x • (x 6 - x 2) := by unfold Wv; module
  rw [this, inner_add_right, real_inner_smul_right]; ring

theorem P4_simple (x : Fin 7 → ℝ³) :
    ⟪x 4 - x 0, x 3 - x 6⟫ = ⟪x 4 - x 0, Wv x⟫ - (1 - lam x) * ⟪x 4 - x 0, x 6 - x 2⟫ := by
  have : x 3 - x 6 = Wv x + (lam x - 1) • (x 6 - x 2) := by unfold Wv; module
  rw [this, inner_add_right, real_inner_smul_right]; ring

theorem n3E_pos (H : WallH x F) (hP : 0 < ⟪x 5 - x 0, x 3 - x 2⟫) (hG : ⟪x 3 - x 5, x 3 - x 2⟫ ≤ 0) :
    0 < ⟪F.N 3, x 6 - x 2⟫ := by
  by_contra hn; push Not at hn
  have hF5 := F5_pos F H.hhp
  have hFB : F5 x ≤ 1 - L5 x := by
    by_contra h'; push Not at h'
    have id := n3_id3 F H.hhp H.hwall
    have wa := n3W_a F
    have hk : 0 < -F.f 3 (x 2) := by linarith [F.neg 3 2 (by decide)]
    have h1 : -F.f 3 (x 2) ≤ ⟪F.N 3, Wv x⟫ := by
      rw [wa]; nlinarith [mul_nonneg H.lamp.le (neg_nonneg.2 hn)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hF5.le, mul_pos (sub_pos.2 h') hk]
  rw [P5_eq F H.hhp H.hwall] at hP
  rw [G5_eq F H.hhp H.hwall] at hG
  exact core5 (y := lam x * chi x - dlt x) (L5_pos F H.hhp H.hwall) (B5_pos F H.hS H.hhp H.hwall) hFB
    H.Qp (D_pos F) H.lamp (by linarith [hP]) (by linarith [hG])

theorem F4_lt (H : WallH x F) (hn3 : 0 ≤ ⟪F.N 3, x 6 - x 2⟫) : F4 x ≤ 1 - L4 x := by
  have hF4 := F4_pos F H.hO H.hR H.hC
  by_contra h'; push Not at h'
  have id := n3_id4 F H.hO H.hR
  have wa := n3W_a F
  have sp := n3_split F
  have hK := K4_nonneg F H.hO H.hR H.hC H.h4
  have hb : 0 < -F.f 3 (x 6) := by linarith [F.neg 3 6 (by decide)]
  have h1 : -F.f 3 (x 6) ≤ ⟪F.N 3, Wv x⟫ := by
    rw [wa]; nlinarith [mul_nonneg (sub_pos.2 H.lam1).le hn3]
  nlinarith [mul_le_mul_of_nonneg_left h1 hF4.le, mul_pos (sub_pos.2 h') hb, mul_nonneg hK hn3]

theorem n3E_neg (H : WallH x F) (hP : 0 < ⟪x 4 - x 0, x 3 - x 6⟫) (hG : ⟪x 3 - x 4, x 3 - x 6⟫ ≤ 0) :
    ⟪F.N 3, x 6 - x 2⟫ < 0 := by
  by_contra hn; push Not at hn
  have hFB := F4_lt H hn
  rw [P4_simple, A4_eq F H.hO H.hR, mu_eq F H.hO H.hR] at hP
  rw [G4_eq F H.hO H.hR] at hG
  exact core4 (y := (1 - lam x) * (⟪x 6 - x 2, x 6 - x 2⟫ - chi x) - dlt x) (F4_pos F H.hO H.hR H.hC)
    (L4_pos F H.hO H.hR) hFB (K4_nonneg F H.hO H.hR H.hC H.h4) H.Qp (D_pos F) (sub_pos.2 H.lam1)
    (by linarith [hP]) (by linarith [hG])

theorem mu_neg_closes (H : WallH x F) (hn3 : 0 < ⟪F.N 3, x 6 - x 2⟫) (hδ : 0 ≤ dlt x)
    (hχ0 : 0 ≤ chi x) (hA4 : 0 < ⟪x 4 - x 0, Wv x⟫) (hμ : ⟪x 4 - x 0, x 6 - x 2⟫ < 0) :
    0 < ⟪x 4 - x 0, x 3 - x 6⟫ ∧ 0 < ⟪x 3 - x 4, x 3 - x 6⟫ := by
  have hK := K4_nonneg F H.hO H.hR H.hC H.h4
  have hBK := B4K4_pos F H.hO H.hR H.h2
  have hDp := D_pos F
  have hFB := F4_lt H hn3.le
  have hL4 := L4_pos F H.hO H.hR
  have hη := sub_pos.2 H.lam1
  constructor
  · rw [P4_simple]; nlinarith [mul_neg_of_pos_of_neg hη hμ]
  · have hχ : ⟪x 6 - x 2, x 6 - x 2⟫ < chi x := by
      by_contra h; push Not at h
      rw [mu_eq F H.hO H.hR] at hμ
      nlinarith [mul_nonneg hK hχ0, mul_nonneg hBK.le (sub_nonneg.2 h)]
    have hy : (1 - lam x) * (⟪x 6 - x 2, x 6 - x 2⟫ - chi x) - dlt x < 0 := by
      nlinarith [mul_pos hη (sub_pos.2 hχ)]
    rw [G4_eq F H.hO H.hR]
    have hF1 : F4 x < 1 := by linarith
    nlinarith [mul_pos (sub_pos.2 hF1) H.Qp, mul_pos (pow_pos hη 2) hDp,
      mul_nonneg (mul_nonneg hK hη.le) hDp.le, mul_pos hL4 (neg_pos.2 hy)]

/-! ## positivity of `A5`, `A4`, and the strictness of `nu A4 + A5 mu` -/

theorem A5_pos (H : WallH x F) (hδ : 0 ≤ dlt x) : 0 < ⟪x 5 - x 0, Wv x⟫ := by
  rw [A5_eq F H.hhp H.hwall]
  nlinarith [mul_pos (F5_pos F H.hhp) H.Qp, mul_nonneg (B5_pos F H.hS H.hhp H.hwall).le hδ]

theorem A4_pos (H : WallH x F) (hδ : 0 ≤ dlt x)
    (hRP : ⟪x 4, Tie236.Vv x⟫ ≤ ⟪x 2, Tie236.Vv x⟫) : 0 < ⟪x 4 - x 0, Wv x⟫ := by
  have hge : dlt x ≤ ⟪x 4 - x 0, Wv x⟫ := by
    rw [inner_sub_left, zW, zW, dlt_V]; linarith
  rcases hδ.lt_or_eq with h | h
  · linarith
  · rw [A4_eq F H.hO H.hR, ← h]
    nlinarith [mul_pos (F4_pos F H.hO H.hR H.hC) H.Qp]

theorem nu_pos_pair (H : WallH x F) (hχ : 0 ≤ chi x) (hA4 : 0 < ⟪x 4 - x 0, Wv x⟫)
    (hA5 : 0 < ⟪x 5 - x 0, Wv x⟫) (hμ : 0 ≤ ⟪x 4 - x 0, x 6 - x 2⟫) :
    0 < (-⟪x 5 - x 0, x 6 - x 2⟫) * ⟪x 4 - x 0, Wv x⟫ + ⟪x 5 - x 0, Wv x⟫ * ⟪x 4 - x 0, x 6 - x 2⟫ := by
  have hν := nu_eq F H.hhp H.hwall
  have hB5 := B5_pos F H.hS H.hhp H.hwall
  rw [hν]
  rcases hχ.lt_or_eq with h | h
  · nlinarith [mul_pos (mul_pos hB5 h) hA4, mul_nonneg hA5.le hμ]
  · have hm := mu_eq F H.hO H.hR
    rw [← h] at hm
    have hBK := B4K4_pos F H.hO H.hR H.h2
    have hDp := D_pos F
    have : 0 < ⟪x 4 - x 0, x 6 - x 2⟫ := by rw [hm]; nlinarith [mul_pos hBK hDp]
    rw [← h]; nlinarith [mul_pos hA5 this]

/-! ## (9) and (10) -/

theorem lemma9 (H : WallH x F) {s t : ℝ} (hs : 0 < s)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hδ : 0 ≤ dlt x) (hχ : 0 ≤ chi x)
    (hRP : ⟪x 4, Tie236.Vv x⟫ ≤ ⟪x 2, Tie236.Vv x⟫) (hP5 : 0 < ⟪x 5 - x 0, x 3 - x 2⟫) :
    Gen.LexAny F := by
  have hA5 := A5_pos H hδ
  have hA4 := A4_pos H hδ hRP
  by_cases hG : 0 < ⟪x 3 - x 5, x 3 - x 2⟫
  · exact closer_edge F H.hO H.hR H.hq hP5 hG
  have hn3 := n3E_pos H hP5 (not_lt.1 hG)
  have hν : 0 ≤ -⟪x 5 - x 0, x 6 - x 2⟫ := by
    rw [nu_eq F H.hhp H.hwall]
    exact mul_nonneg (B5_pos F H.hS H.hhp H.hwall).le hχ
  by_cases hμ : 0 ≤ ⟪x 4 - x 0, x 6 - x 2⟫
  · refine closer_T5 H hs hx3 _ _ rfl rfl hν hA5 ?_ hn3 ?_
    · rw [P5_simple] at hP5; exact hP5
    · simp only [inner_add_right, real_inner_smul_right]
      linarith [nu_pos_pair H hχ hA4 hA5 hμ]
  · push Not at hμ
    obtain ⟨h1, h2⟩ := mu_neg_closes H hn3 hδ hχ hA4 hμ
    exact closer_edge_m F H.hO H.hR H.hr h1 h2

theorem lemma10 (H : WallH x F) {s t : ℝ} (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hδ : 0 ≤ dlt x) (hχ : 0 ≤ chi x)
    (hRP : ⟪x 4, Tie236.Vv x⟫ ≤ ⟪x 2, Tie236.Vv x⟫) (hP4 : 0 < ⟪x 4 - x 0, x 3 - x 6⟫)
    (hμ : 0 ≤ ⟪x 4 - x 0, x 6 - x 2⟫) : Gen.LexAny F := by
  have hA5 := A5_pos H hδ
  have hA4 := A4_pos H hδ hRP
  by_cases hG : 0 < ⟪x 3 - x 4, x 3 - x 6⟫
  · exact closer_edge_m F H.hO H.hR H.hr hP4 hG
  have hn3 := n3E_neg H hP4 (not_lt.1 hG)
  refine closer_T4 H ht hx3 _ _ rfl rfl hμ hA4 ?_ hn3 ?_
  · rw [P4_simple] at hP4; exact hP4
  · simp only [inner_add_right, real_inner_smul_right]
    have := nu_pos_pair H hχ hA4 hA5 hμ
    have hν := nu_eq F H.hhp H.hwall
    nlinarith [this, hν]

/-! ## the reduction of `WallN2Rest` to the edge residue -/

/-- The extra hypotheses (12) of Astra A28 sec. 4 (all in physical inner products):
`n4(W) < 0 or delta = 0`, `R < P`, `S < P`, `chi > 0`, `P5 <= 0`, `P4 <= 0 or (mu < 0 and G4 <= 0)`. -/
def EdgeHyp (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  (0 < ⟪F.N 4, Tie236.Vv x⟫ ∨ ⟪x 2, Tie236.Vv x⟫ = ⟪x 0, Tie236.Vv x⟫) ∧
  ⟪x 4, Tie236.Vv x⟫ < ⟪x 2, Tie236.Vv x⟫ ∧ ⟪x 5, Tie236.Vv x⟫ < ⟪x 2, Tie236.Vv x⟫ ∧
  0 < ⟪x 6 - x 2, x 0 - x 2⟫ ∧ ⟪x 5 - x 0, x 3 - x 2⟫ ≤ 0 ∧
  (⟪x 4 - x 0, x 3 - x 6⟫ ≤ 0 ∨ (⟪x 4 - x 0, x 6 - x 2⟫ < 0 ∧ ⟪x 3 - x 4, x 3 - x 6⟫ ≤ 0))

theorem wall2_core (H : WallH x F) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hh : ¬(LL x (Tie236.Vv x) (x 6 - x 2) (-F.N 7) 0 2 ∨ LL x (Tie236.Vv x) (x 6 - x 2) (-F.N 7) 6 4 ∨
      LL x (Tie236.Vv x) (x 6 - x 2) (-F.N 7) 0 4))
    (hc : ¬(⟪x 2, Tie236.Vv x⟫ < ⟪x 0, Tie236.Vv x⟫ ∧ ⟪x 6 - x 2, x 0 - x 2⟫ < 0)) :
    Gen.LexAny F ∨ EdgeHyp x F := by
  have hS := H.hS
  have hx := Minimality.H24.SAT.inj_of_fac F
  have e26 : ⟪x 2, Tie236.Vv x⟫ = ⟪x 6, Tie236.Vv x⟫ := footVec_tie (hx.ne (by decide))
  have hdlt := dlt_V x
  have nO : ¬(⟪x 0, Tie236.Vv x⟫ < ⟪x 2, Tie236.Vv x⟫) := fun h => hh (Or.inl (ll_of_lt h))
  have nR : ¬(⟪x 6, Tie236.Vv x⟫ < ⟪x 4, Tie236.Vv x⟫) := fun h => hh (Or.inr (Or.inl (ll_of_lt h)))
  have hδ : 0 ≤ dlt x := by rw [hdlt]; linarith [not_lt.1 nO]
  have hRP : ⟪x 4, Tie236.Vv x⟫ ≤ ⟪x 2, Tie236.Vv x⟫ := by rw [e26]; exact not_lt.1 nR
  have hχ : 0 ≤ chi x := by
    rcases hδ.lt_or_eq with h | h
    · by_contra hn; push Not at hn
      exact hc ⟨by rw [hdlt] at h; linarith, hn⟩
    · have heq : ⟪x 0, Tie236.Vv x⟫ = ⟪x 2, Tie236.Vv x⟫ := by rw [hdlt] at h; linarith
      by_contra hn; push Not at hn
      apply hh; left
      refine ll_of_eq_lt heq ?_
      have : ⟪x 0 - x 2, x 6 - x 2⟫ = chi x := real_inner_comm _ _
      rw [inner_sub_left] at this; linarith
  by_cases h0 : chi x = 0
  · left
    refine lemma9 H hs hx3 hδ hχ hRP ?_
    rw [P5_simple, nu_eq F H.hhp H.hwall, h0]
    simpa using A5_pos H hδ
  have hχp : 0 < chi x := lt_of_le_of_ne hχ (Ne.symm h0)
  have key : Gen.LexAny F ∨ ((0 < ⟪F.N 4, Tie236.Vv x⟫ ∨ ⟪x 2, Tie236.Vv x⟫ = ⟪x 0, Tie236.Vv x⟫) ∧
      ⟪x 4, Tie236.Vv x⟫ < ⟪x 2, Tie236.Vv x⟫ ∧ ⟪x 5, Tie236.Vv x⟫ < ⟪x 2, Tie236.Vv x⟫) := by
    rcases hδ.lt_or_eq with hpos | hz
    · have hPO : ⟪x 2, Tie236.Vv x⟫ < ⟪x 0, Tie236.Vv x⟫ := by rw [hdlt] at hpos; linarith
      rcases H.h4.lt_or_eq with h4s | h4z
      · by_cases hSP : ⟪x 2, Tie236.Vv x⟫ ≤ ⟪x 5, Tie236.Vv x⟫
        · left; exact closer_C2 H h4s hpos hχ hRP hSP
        · push Not at hSP
          rcases hRP.lt_or_eq with hlt | heq
          · right; exact ⟨Or.inl h4s, hlt, hSP⟩
          · left; exact closer_C3 H h4s hpos hχp heq hSP
      · left; exact closer_V_negA F hS H.hC.1 H.h2 h4z.symm hPO
    · have hz' : ⟪x 0, Tie236.Vv x⟫ ≤ ⟪x 2, Tie236.Vv x⟫ := by rw [hdlt] at hz; linarith
      obtain ⟨a, b⟩ := Tie236.i3_of F hS hz'
      right; exact ⟨Or.inr (by rw [hdlt] at hz; linarith), a, b⟩
  rcases key with hL | ⟨e1, e2, e3⟩
  · exact Or.inl hL
  by_cases hP5 : 0 < ⟪x 5 - x 0, x 3 - x 2⟫
  · exact Or.inl (lemma9 H hs hx3 hδ hχ hRP hP5)
  push Not at hP5
  by_cases hP4 : 0 < ⟪x 4 - x 0, x 3 - x 6⟫
  · by_cases hμ : 0 ≤ ⟪x 4 - x 0, x 6 - x 2⟫
    · exact Or.inl (lemma10 H ht hx3 hδ hχ hRP hP4 hμ)
    · push Not at hμ
      by_cases hG : 0 < ⟪x 3 - x 4, x 3 - x 6⟫
      · exact Or.inl (closer_edge_m F H.hO H.hR H.hr hP4 hG)
      · exact Or.inr ⟨e1, e2, e3, hχp, hP5, Or.inr ⟨hμ, not_lt.1 hG⟩⟩
  · exact Or.inr ⟨e1, e2, e3, hχp, hP5, Or.inl (not_lt.1 hP4)⟩

/-- **WallN2Edges** (Astra A28 (12)): the wall residue with the extra hypotheses `EdgeHyp`. -/
def WallN2Edges : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t → Yf x 3 1 ≤ 1 →
    Yf x 3 2 ≤ 1 → ¬ U36g.Residue236 F → ⟪F.N 2, Tie236.Vv x⟫ = 0 → 0 ≤ ⟪F.N 4, Tie236.Vv x⟫ →
    ¬ (LL x (Tie236.Vv x) (x 6 - x 2) (-F.N 7) 0 2 ∨ LL x (Tie236.Vv x) (x 6 - x 2) (-F.N 7) 6 4 ∨
      LL x (Tie236.Vv x) (x 6 - x 2) (-F.N 7) 0 4) →
    ¬ (⟪x 2, Tie236.Vv x⟫ < ⟪x 0, Tie236.Vv x⟫ ∧ ⟪x 6 - x 2, x 0 - x 2⟫ < 0) →
    EdgeHyp x F → False

theorem wallN2Rest_of_edges (h : WallN2Edges) : Tie236.WallN2Rest := by
  intro x F s t hCR hq hr hR h2 h4 hh hc
  have hO : OB1 x := hCR.1
  have hLx : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have hHR := Wire60.holeRows_of_qr hCR hq hr
  have hq' : oblX2 x 3 ≤ 1 := by rw [← Wire60.yq F]; exact hq
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact hr
  have hC : CbarIn x := ChainTails3.cbarIn_of_coreRestDomain hCR
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  rcases wall2_core (F := F) ⟨hO, hHR, hC, hq', hr', h2, h4⟩ hs ht hx3 hh hc with hL | he
  · exact hLx hL
  · exact h x F s t hCR hq hr hR h2 h4 hh hc he

/-! ## the mirror -/

def EdgeHyp4 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  (0 < ⟪F.N 2, Tie236.Vv x⟫ ∨ ⟪x 6, Tie236.Vv x⟫ = ⟪x 0, Tie236.Vv x⟫) ∧
  ⟪x 5, Tie236.Vv x⟫ < ⟪x 6, Tie236.Vv x⟫ ∧ ⟪x 4, Tie236.Vv x⟫ < ⟪x 6, Tie236.Vv x⟫ ∧
  0 < ⟪x 2 - x 6, x 0 - x 6⟫ ∧ ⟪x 4 - x 0, x 3 - x 6⟫ ≤ 0 ∧
  (⟪x 5 - x 0, x 3 - x 2⟫ ≤ 0 ∨ (⟪x 5 - x 0, x 2 - x 6⟫ < 0 ∧ ⟪x 3 - x 5, x 3 - x 2⟫ ≤ 0))

theorem wall4_core (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x) (hC : CbarIn x)
    (hq : oblX2 x 3 ≤ 1) (hr : oblX6 x 3 ≤ 1) (h4 : ⟪F.N 4, Tie236.Vv x⟫ = 0)
    (h2 : 0 ≤ ⟪F.N 2, Tie236.Vv x⟫) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hh : ¬(LL x (Tie236.Vv x) (x 2 - x 6) (-F.N 7) 2 5 ∨ LL x (Tie236.Vv x) (x 2 - x 6) (-F.N 7) 0 6 ∨
      LL x (Tie236.Vv x) (x 2 - x 6) (-F.N 7) 0 5))
    (hc : ¬(⟪x 2, Tie236.Vv x⟫ < ⟪x 0, Tie236.Vv x⟫ ∧ ⟪x 2 - x 6, x 0 - x 6⟫ < 0)) :
    Gen.LexAny F ∨ EdgeHyp4 x F := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have e26 : ⟪x 2, Tie236.Vv x⟫ = ⟪x 6, Tie236.Vv x⟫ := footVec_tie (hx.ne (by decide))
  have hV : Tie236.Vv (x ∘ Minimality.T24.Sym.pi24) = Tie236.Vv x :=
    Minimality.A20Mirror.footVec_swap (x 2) (x 6) (x 3) (hx.ne (by decide))
  have H' : WallH (x ∘ Minimality.T24.Sym.pi24) (Minimality.T24.Sym.sym24 F) :=
    ⟨Minimality.A20Mirror.ob1_comp_pi24 hO, Minimality.A20Mirror.holeRows_comp_pi24 F hR,
      (Minimality.T24.Sym.cbarIn_comp_pi24 x).2 hC,
      by rw [Minimality.A20Mirror.oblX2_pi24_3]; exact hr,
      by rw [Minimality.A20Mirror.oblX6_pi24_3]; exact hq,
      by rw [hV, Minimality.T24.Sym.sym24_N, show Minimality.T24.Sym.sig24 2 = 4 by decide]; exact h4,
      by rw [hV, Minimality.T24.Sym.sym24_N, show Minimality.T24.Sym.sig24 4 = 2 by decide]; exact h2⟩
  have hx3' : (x ∘ Minimality.T24.Sym.pi24) 3 - (x ∘ Minimality.T24.Sym.pi24) 0 =
      t • ((x ∘ Minimality.T24.Sym.pi24) 4 - (x ∘ Minimality.T24.Sym.pi24) 0) +
      s • ((x ∘ Minimality.T24.Sym.pi24) 5 - (x ∘ Minimality.T24.Sym.pi24) 0) := by
    show x 3 - x 0 = t • (x 5 - x 0) + s • (x 4 - x 0)
    rw [hx3, add_comm]
  have hh' : ¬(LL (x ∘ Minimality.T24.Sym.pi24) (Tie236.Vv (x ∘ Minimality.T24.Sym.pi24))
        ((x ∘ Minimality.T24.Sym.pi24) 6 - (x ∘ Minimality.T24.Sym.pi24) 2)
        (-(Minimality.T24.Sym.sym24 F).N 7) 0 2 ∨
      LL (x ∘ Minimality.T24.Sym.pi24) (Tie236.Vv (x ∘ Minimality.T24.Sym.pi24))
        ((x ∘ Minimality.T24.Sym.pi24) 6 - (x ∘ Minimality.T24.Sym.pi24) 2)
        (-(Minimality.T24.Sym.sym24 F).N 7) 6 4 ∨
      LL (x ∘ Minimality.T24.Sym.pi24) (Tie236.Vv (x ∘ Minimality.T24.Sym.pi24))
        ((x ∘ Minimality.T24.Sym.pi24) 6 - (x ∘ Minimality.T24.Sym.pi24) 2)
        (-(Minimality.T24.Sym.sym24 F).N 7) 0 4) := by
    intro h
    rw [hV] at h
    apply hh
    rcases h with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hc' : ¬(⟪(x ∘ Minimality.T24.Sym.pi24) 2, Tie236.Vv (x ∘ Minimality.T24.Sym.pi24)⟫ <
        ⟪(x ∘ Minimality.T24.Sym.pi24) 0, Tie236.Vv (x ∘ Minimality.T24.Sym.pi24)⟫ ∧
      ⟪(x ∘ Minimality.T24.Sym.pi24) 6 - (x ∘ Minimality.T24.Sym.pi24) 2,
        (x ∘ Minimality.T24.Sym.pi24) 0 - (x ∘ Minimality.T24.Sym.pi24) 2⟫ < 0) := by
    rintro ⟨a, b⟩
    rw [hV] at a
    exact hc ⟨by rw [e26]; exact a, b⟩
  rcases wall2_core H' ht hs hx3' hh' hc' with hL | e
  · exact Or.inl (Minimality.T24.Sym.lexAny_sym F hL)
  · right
    rw [EdgeHyp] at e
    rw [hV] at e
    exact e

def WallN4Edges : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t → Yf x 3 1 ≤ 1 →
    Yf x 3 2 ≤ 1 → ¬ U36g.Residue236 F → ⟪F.N 4, Tie236.Vv x⟫ = 0 → 0 ≤ ⟪F.N 2, Tie236.Vv x⟫ →
    ¬ (LL x (Tie236.Vv x) (x 2 - x 6) (-F.N 7) 2 5 ∨ LL x (Tie236.Vv x) (x 2 - x 6) (-F.N 7) 0 6 ∨
      LL x (Tie236.Vv x) (x 2 - x 6) (-F.N 7) 0 5) →
    ¬ (⟪x 2, Tie236.Vv x⟫ < ⟪x 0, Tie236.Vv x⟫ ∧ ⟪x 2 - x 6, x 0 - x 6⟫ < 0) →
    EdgeHyp4 x F → False

theorem wallN4Rest_of_edges (h : WallN4Edges) : Tie236.WallN4Rest := by
  intro x F s t hCR hq hr hR h4 h2 hh hc
  have hO : OB1 x := hCR.1
  have hLx : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have hHR := Wire60.holeRows_of_qr hCR hq hr
  have hq' : oblX2 x 3 ≤ 1 := by rw [← Wire60.yq F]; exact hq
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact hr
  have hC : CbarIn x := ChainTails3.cbarIn_of_coreRestDomain hCR
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  rcases wall4_core F hO hHR hC hq' hr' h4 h2 hs ht hx3 hh hc with hL | he
  · exact hLx hL
  · exact h x F s t hCR hq hr hR h4 h2 hh hc he
end Minimality.WallEdges
