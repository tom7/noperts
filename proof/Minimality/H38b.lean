module

public import Minimality.H38
public import Minimality.A36b
public import Minimality.A38b

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1 Minimality.B17Bridge
open Minimality.ResS37 Minimality.O38Pencil Minimality.A33Sec3 Minimality.O38SubC Minimality.A33CDE
open Minimality.A33Rows Minimality.A34 Minimality.A35 Minimality.A36 Minimality.A37 Minimality.Crown38
open Minimality.NSCrown Minimality.NSCrown2 Minimality.H38 Minimality.A36b
open Filter Topology

namespace Minimality.H38b

variable {x : Fin 7 → ℝ³}

/-! ## weak-box pure lemmas (Astra A39 section 2b) -/

/-- `f7_pure` with the WEAK box `w (X + i) <= g + i` (and `g > 0`). -/
theorem f7_pure_w {g i j k X p q r w h α β γ : ℝ} (hi : 0 ≤ i) (hk : 0 ≤ k) (hw : 0 < w) (hg : 0 < g)
    (hwp : w * p = q + r - 1) (hq : q ≤ 1) (hr : 1 < r) (hbox : w * (X + i) ≤ g + i)
    (hcrown : 0 ≤ p * (g - w * i) + (q - 1) * (w * X - i) - r * (j + w * k))
    (hu : 0 < g - 2 * w * i + w ^ 2 * X) (hβ : 0 < β) (hγ : 0 < γ) (hh : h < 1)
    (hrow : h - 1 = α * (g + i) - β * (X + i) + γ * (k - j)) : w * α < β + γ := by
  by_contra hc
  push Not at hc
  have s1 : w * r * (j + w * k) ≤ r * (g - w * i) := by
    have e1 : w * (p * (g - w * i) + (q - 1) * (w * X - i) - r * (j + w * k)) ≥ 0 := mul_nonneg hw.le hcrown
    have e2 : (1 - q) * (g - 2 * w * i + w ^ 2 * X) ≥ 0 := mul_nonneg (by linarith) hu.le
    have e4 : w * p * (g - w * i) = (q + r - 1) * (g - w * i) := by rw [hwp]
    nlinarith [e1, e2, e4]
  have s2 : w * (j + w * k) ≤ g - w * i := by
    by_contra hn
    push Not at hn
    nlinarith [mul_lt_mul_of_pos_left hn (by linarith : (0:ℝ) < r)]
  have s3 : 0 ≤ g + i - w * j + w * k := by
    nlinarith [mul_nonneg hw.le hk, mul_nonneg hw.le hi, mul_nonneg hw.le (mul_nonneg hw.le hk)]
  have s4 : 0 ≤ (g + i) - w * (X + i) := by linarith
  have s5 : 0 ≤ (β + γ) * (g + i) - w * β * (X + i) + w * γ * (k - j) := by
    nlinarith [mul_nonneg hβ.le s4, mul_nonneg hγ.le s3]
  have s6 : w * (h - 1) < 0 := mul_neg_of_pos_of_neg hw (by linarith)
  have s7 : w * (h - 1) = w * α * (g + i) - w * β * (X + i) + w * γ * (k - j) := by rw [hrow]; ring
  have hgi : 0 < g + i := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hc hgi.le]

/-- `pure3` with the WEAK box. -/
theorem pure3_w {g i j k X Y w : ℝ} (hw : 1 ≤ w) (hi : 0 ≤ i) (hk : 0 ≤ k)
    (hmir : g + j ≤ w * (Y + j)) (hbox : w * (X + i) ≤ g + i) (hcj : w * (j + w * k) ≤ g - w * i) :
    X ≤ w * Y ∧ j ≤ w * Y := by
  have hw0 : 0 < w := by linarith
  have m1 : g - (w - 1) * j ≤ w * Y := by nlinarith
  have s : w * j ≤ g := by nlinarith [mul_nonneg hw0.le (mul_nonneg hw0.le hk), mul_nonneg hw0.le hi]
  have hgX : w * X ≤ g := by nlinarith [mul_nonneg (sub_nonneg.2 hw) hi]
  have key : g ≤ w * (w * Y) := by
    nlinarith [mul_le_mul_of_nonneg_left m1 hw0.le, mul_nonneg (sub_nonneg.2 hw) (sub_nonneg.2 s)]
  constructor
  · by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_left hc hw0]
  · by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_left hc hw0]

/-- `gate23_of_b17` on `H38Facts` (via `ca_cut`; no box row). -/
theorem gate23_w {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : H38Facts x F s t)
    (hik : ⟪x 0 - x 1, x 2 - x 1⟫ < ⟪x 2 - x 1, x 6 - x 1⟫)
    (hKL : F.f 6 (x 6) ≤ F.f 6 (x 0)) : Gen.LexAny F := by
  have hCR := h38_dom hF
  have hO : OB1 x := hCR.1
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hw := w_pos hCR
  have hp := p_pos F
  have hr : 0 < Yf x 3 2 := by linarith [h38_hr hF]
  have hq := h38_hq hF
  have hwp := w_mul_p F
  have hx3 := hxY F 3
  obtain ⟨-, -, -, hRH⟩ := Minimality.A33Rows.crown_pack hCR (h38_hr hF)
  have hmr := (mirror_rows hCR hq).1
  have e2 : x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) := by abel
  have hcap : ⟪x 0 - x 1, x 0 - x 6⟫ ≤ omega3 x * ⟪x 6 - x 1, x 6 - x 0⟫ := by
    have e3 : ⟪x 0 - x 1, x 0 - x 6⟫ = ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
      rw [← inner_sub_right]; congr 1; abel
    have e4 : ⟪x 6 - x 1, x 6 - x 0⟫ = ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
      rw [real_inner_comm (x 6 - x 1) (x 0 - x 1), ← inner_sub_right]; congr 1
    rw [e3, e4]; linarith
  have hl := hl_of_fac F hCR
  have hik' : 0 < ⟪x 2 - x 1, x 6 - x 0⟫ := by
    have := real_inner_comm (x 0 - x 1) (x 2 - x 1)
    rw [e2, inner_sub_right]
    linarith
  exact Minimality.A34.ca_cut F hO hinj hw hp hr hq hwp hx3 hRH hcap hKL hl hik'

/-! ## `Surv48` on `H38Facts` (Astra A39 section 3) -/

set_option maxHeartbeats 800000 in
/-- scalar core: `S . E < 0`, i.e. `p D + (r - 1) chi > 0`, with the weak box. -/
theorem se_pure {g i j k X Y p q r w d e f : ℝ} (hw : 0 < w) (hp : 0 < p) (hq0 : 0 < q) (hq : q ≤ 1)
    (hr : 1 < r) (hwp : w * p = q + r - 1) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hX : 0 < X)
    (hCS : j ^ 2 < g * Y) (hD : w * (X + i) ≤ g + i)
    (hT : 0 ≤ p * (g - w * i) + (q - 1) * (w * X - i) - r * (j + w * k)) (hf : 0 < f)
    (hRN : p * (d - 1) * g - p * e * i - p * f * j - (q - 1) * (d - 1) * i + (q - 1) * e * X
      - (q - 1) * f * k - r * (d - 1) * j - r * e * k + r * f * Y ≤ 0) :
    0 < p * (g + i - w * (X + i)) + (r - 1) * (X + i + k - j) := by
  have hD0 : 0 ≤ g + i - w * (X + i) := by linarith
  set T0 := p * (g - w * i) + (q - 1) * (w * X - i) - r * (j + w * k) with hT0
  have P1 : p * (g + i - w * (X + i)) + r * (X + i + k - j) =
      T0 + (1 - q) * (1 + w) * X + (r + p + q - 1) * i + r * (1 + w) * k := by
    rw [hT0]; linear_combination (-X) * hwp
  have t1 : 0 ≤ (1 - q) * (1 + w) * X := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hX.le
  have t2 : 0 ≤ (r + p + q - 1) * i := mul_nonneg (by linarith) hi
  have t3 : 0 ≤ r * (1 + w) * k := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hk
  have hP1 : 0 ≤ p * (g + i - w * (X + i)) + r * (X + i + k - j) := by rw [P1]; linarith
  have hpD : 0 ≤ p * (g + i - w * (X + i)) := mul_nonneg hp.le hD0
  by_contra hcon
  push Not at hcon
  have hid : r * (p * (g + i - w * (X + i)) + (r - 1) * (X + i + k - j)) =
      p * (g + i - w * (X + i)) + (r - 1) * (p * (g + i - w * (X + i)) + r * (X + i + k - j)) := by ring
  have hz1 : p * (g + i - w * (X + i)) = 0 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ r - 1) hP1, mul_nonpos_of_nonneg_of_nonpos (by linarith : (0:ℝ) ≤ r) hcon]
  have hz2 : p * (g + i - w * (X + i)) + r * (X + i + k - j) = 0 := by
    have : (r - 1) * (p * (g + i - w * (X + i)) + r * (X + i + k - j)) ≤ 0 := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : (0:ℝ) ≤ r) hcon]
    have h0 : (r - 1) * (p * (g + i - w * (X + i)) + r * (X + i + k - j)) = 0 :=
      le_antisymm this (mul_nonneg (by linarith) hP1)
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · exact h
  rw [P1] at hz2
  have hT00 : T0 = 0 := by linarith
  have hq1 : q = 1 := by
    by_contra hne
    have : 0 < (1 - q) * (1 + w) * X :=
      mul_pos (mul_pos (by have := lt_of_le_of_ne hq hne; linarith) (by linarith)) hX
    linarith
  have hi0 : i = 0 := by
    by_contra hne
    have : 0 < (r + p + q - 1) * i := mul_pos (by linarith) (lt_of_le_of_ne hi (Ne.symm hne))
    linarith
  have hk0 : k = 0 := by
    by_contra hne
    have : 0 < r * (1 + w) * k := mul_pos (mul_pos (by linarith) (by linarith)) (lt_of_le_of_ne hk (Ne.symm hne))
    linarith
  subst hq1 hi0 hk0
  have hrw : r = w * p := by linarith
  have hgj : g = w * j := by
    rw [hT0] at hT00
    have : p * (g - w * j) = 0 := by
      subst hrw; linear_combination hT00
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hp.ne'
    · linarith
  have hwY : w * Y ≤ j := by
    subst hrw
    have : p * (f * (w * Y - j)) ≤ 0 := by
      have e : p * (f * (w * Y - j)) = p * (d - 1) * g - p * f * j - w * p * (d - 1) * j + w * p * f * Y := by
        rw [hgj]; ring
      nlinarith [hRN]
    have h2 : f * (w * Y - j) ≤ 0 := by
      by_contra hn; push Not at hn
      nlinarith [mul_pos hp hn]
    by_contra hn; push Not at hn
    nlinarith [mul_pos hf (sub_pos.2 hn)]
  have : g * Y ≤ j ^ 2 := by
    calc g * Y = j * (w * Y) := by rw [hgj]; ring
      _ ≤ j * j := mul_le_mul_of_nonneg_left hwY hj
      _ = j ^ 2 := by ring
  linarith

theorem SE_eq (F : S0xFac 9 s0x_S24 x) :
    ⟪x 3, x 2 - x 0⟫ - ⟪x 6, x 2 - x 0⟫ =
      -(Yf x 3 0 * (gG x + gI x - omega3 x * (gX x + gI x)) +
        (Yf x 3 2 - 1) * (gX x + gI x + gK x - gJ x)) := by
  have hw := w_mul_p F
  have hxx := hxY F 3
  rw [← inner_sub_left]
  have e : x 3 - x 6 = Yf x 3 0 • (x 0 - x 1) + Yf x 3 1 • (x 2 - x 1) + (Yf x 3 2 - 1) • (x 6 - x 1) := by
    have : x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) := by abel
    rw [this, hxx]; module
  have hE : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
  rw [e, hE, me_expand]
  simp only [gG, gI, gX, gK, gJ]
  linear_combination (-(⟪x 2 - x 1, x 2 - x 1⟫ + -⟪x 0 - x 1, x 2 - x 1⟫)) * hw

theorem RN_eq (F : S0xFac 9 s0x_S24 x) :
    ⟪x 3 - x 2, x 5 - x 0⟫ =
      Yf x 3 0 * (Yf x 5 0 - 1) * gG x - Yf x 3 0 * Yf x 5 1 * gI x - Yf x 3 0 * Yf x 5 2 * gJ x
      - (Yf x 3 1 - 1) * (Yf x 5 0 - 1) * gI x + (Yf x 3 1 - 1) * Yf x 5 1 * gX x
      - (Yf x 3 1 - 1) * Yf x 5 2 * gK x - Yf x 3 2 * (Yf x 5 0 - 1) * gJ x - Yf x 3 2 * Yf x 5 1 * gK x
      + Yf x 3 2 * Yf x 5 2 * gY x := by
  have e3 : x 3 - x 2 = Yf x 3 0 • (x 0 - x 1) + (Yf x 3 1 - 1) • (x 2 - x 1) + Yf x 3 2 • (x 6 - x 1) := by
    have := hxY F 3
    have e2 : x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) := by abel
    rw [e2, this]; module
  have e5 : x 5 - x 0 = (Yf x 5 0 - 1) • (x 0 - x 1) + Yf x 5 1 • (x 2 - x 1) + Yf x 5 2 • (x 6 - x 1) := by
    have := hxY F 5
    rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, this]; module
  rw [e3, e5]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, gG, gI, gX, gK, gJ, gY]
  have c1 := real_inner_comm (x 0 - x 1) (x 2 - x 1)
  have c2 := real_inner_comm (x 0 - x 1) (x 6 - x 1)
  have c3 := real_inner_comm (x 2 - x 1) (x 6 - x 1)
  rw [c1, c2, c3]
  ring

/-- **`Surv48` on `H38Facts`** (no strict box): `S . E < 0` plus the `e5_P1` / `e5_P2` closers. -/
theorem surv48_h38 {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (hF : H38Facts x F s t) : Wire60.Surv48 x F := by
  have hCR := h38_dom hF
  have hO : OB1 x := hCR.1
  have hnl := h38_hnl hF
  have hq := h38_hq hF
  have hr := h38_hr hF
  obtain ⟨h3r, -⟩ := A33Rows.rows hCR hr
  have hSE : ⟪x 3, x 2 - x 0⟫ < ⟪x 6, x 2 - x 0⟫ := by
    have hbox := hF.hD
    have g00 : Gm x 0 0 = gG x := rfl
    have g01 : Gm x 0 1 = -gI x := by simp only [gI, neg_neg]; rfl
    have g11 : Gm x 1 1 = gX x := rfl
    rw [g00, g01, g11] at hbox
    have hRN : ⟪x 3 - x 2, x 5 - x 0⟫ ≤ 0 := by
      rw [show x 3 - x 2 = (x 3 - x 0) - (x 2 - x 0) by abel, inner_sub_left]; linarith
    rw [RN_eq F] at hRN
    have := se_pure (g := gG x) (i := gI x) (j := gJ x) (k := gK x) (X := gX x) (Y := gY x)
      (p := Yf x 3 0) (q := Yf x 3 1) (r := Yf x 3 2) (w := omega3 x) (d := Yf x 5 0) (e := Yf x 5 1)
      (f := Yf x 5 2) (w_pos hCR) (p_pos F) (yf_pos' F 3 (by decide)).2.1 hq hr (w_mul_p F) (gI_nn hO) (gJ_nn hO)
      (gK_nn hO) (gX_pos F) (gGY_gt F) (by linarith) (hcrown_of_h F hF) (yf52_pos' F) hRN
    have e := SE_eq F
    linarith
  by_contra hn
  unfold Wire60.Surv48 at hn
  push Not at hn
  obtain ⟨h8, hn2⟩ := hn
  apply hnl
  rcases lt_or_ge ⟪x 6, x 2 - x 0⟫ ⟪x 1, x 2 - x 0⟫ with h61 | h16
  · exact C2Up025.e5_P1 F h8 hSE h61 hF.e52
  · exact C2Up025.e5_P2 F h8 (hn2 h16) hSE (C2Up025.z0_lt_z1_e F hO)

-- from O38Pencil.F7_pos
theorem F7_pos_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) {h : ℝ} (hh : In1 x h) :
    0 < Fv F 7 h := by
  have hCR := h38_dom hF
  have hO : OB1 x := hCR.1
  rw [F7_eq]
  refine mul_pos (c7_pos F) ?_
  have hbox := hF.hD
  have g00 : Gm x 0 0 = gG x := rfl
  have g01 : Gm x 0 1 = -gI x := by simp only [gI, neg_neg]; rfl
  have g11 : Gm x 1 1 = gX x := rfl
  rw [g00, g01, g11] at hbox
  have := f7_pure_w (g := gG x) (i := gI x) (j := gJ x) (k := gK x) (X := gX x) (p := Yf x 3 0) (q := Yf x 3 1)
    (r := Yf x 3 2) (w := omega3 x) (h := h) (α := aZ x h) (β := bZ x h) (γ := cZ x h) (gI_nn hO)
    (gK_nn hO) (w_pos hCR) (gG_pos F) (w_mul_p F) (h38_hq hF) (h38_hr hF) (by linarith) (hcrown_of_h F hF)
    (hu_pos F hO) (bZ_pos F hO hh.1) (cZ_pos F hO hh.1) hh.2.2 (hm1_eq F h)
  linarith

-- from O38Pencil.F8_pos_of_F4
theorem F8_pos_of_F4_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) {h : ℝ} (hh : In1 x h)
    (h4 : 0 ≤ Fv F 4 h) : 0 < Fv F 8 h := by
  have hCR := h38_dom hF
  have hO : OB1 x := hCR.1
  have hα := aZ_pos F hh.1
  have hβ := bZ_pos F hO hh.1
  have hw := w_pos hCR
  have hwp := w_mul_p F
  obtain ⟨hp3, -, -⟩ := yf_pos' F 3 (by decide)
  obtain ⟨ha, hb, -⟩ := yf_pos' F 4 (by decide)
  have f7 := F7_pos_w F hF hh
  rw [F7_eq] at f7
  have hc7 := c7_pos F
  have f7' : 0 < bZ x h + cZ x h - omega3 x * aZ x h := pos_of_mul_pos_right f7 hc7.le
  -- facet 7 at 4 and at 3
  have e73 := f_expand F 7 3
  have e74 := f_expand F 7 4
  have hA7 : F.f 7 (x 0) - F.f 7 (x 1) = -(-F.f 7 (x 1)) * omega3 x := by
    have : Yf x 3 0 * (F.f 7 (x 0) - F.f 7 (x 1)) = Yf x 3 0 * (-(-F.f 7 (x 1)) * omega3 x) := by
      rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e73
      linear_combination (-1) * e73 + (-F.f 7 (x 1)) * hwp
    exact mul_left_cancel₀ hp3.ne' this
  have f74 := F.neg 7 4 (by decide)
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e74
  have hadd : 0 < omega3 x * Yf x 4 0 - Yf x 4 1 - Yf x 4 2 + 1 := by
    rw [hA7] at e74
    have h1 := F.neg 7 1 (by decide)
    by_contra hn
    push Not at hn
    have : 0 ≤ F.f 7 (x 1) * (omega3 x * Yf x 4 0 - Yf x 4 1 - Yf x 4 2 + 1) :=
      mul_nonneg_of_nonpos_of_nonpos h1.le hn
    nlinarith
  -- facets 8 and 4
  have e83 := f_expand F 8 3
  have e84 := f_expand F 8 4
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e83
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e84
  have e44 := f_expand F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e44
  have n80 := F.neg 8 0 (by decide)
  have n82 := F.neg 8 2 (by decide)
  have n81 := F.neg 8 1 (by decide)
  have n42 := F.neg 4 2 (by decide)
  have n41 := F.neg 4 1 (by decide)
  have F8e : Fv F 8 h = (-F.f 8 (x 1)) * (aZ x h + bZ x h + cZ x h) - (-F.f 8 (x 0)) * aZ x h -
      (-F.f 8 (x 2)) * bZ x h := by
    rw [Fv_eq, F.zero 8 6 (by decide)]; ring
  have F4e : Fv F 4 h = (-F.f 4 (x 1)) * (aZ x h + bZ x h + cZ x h) - (-F.f 4 (x 2)) * bZ x h := by
    rw [Fv_eq, F.zero 4 0 (by decide), F.zero 4 6 (by decide)]; ring
  rw [F4e] at h4
  rw [F8e]
  have := f8_of_f4_pure (c8 := -F.f 8 (x 1)) (u0 := -F.f 8 (x 0)) (u2 := -F.f 8 (x 2)) (c4 := -F.f 4 (x 1))
    (g2 := -F.f 4 (x 2)) (a := Yf x 4 0) (b := Yf x 4 1) (c := Yf x 4 2) (p := Yf x 3 0) (q := Yf x 3 1)
    (r := Yf x 3 2) (w := omega3 x) (α := aZ x h) (β := bZ x h) (γ := cZ x h)
    (neg_pos.2 n81) (neg_pos.2 n80) (neg_pos.2 n82) (neg_pos.2 n41) ha hb hp3 hα
    (by linear_combination e83) (by linear_combination e84) (by linear_combination e44) hwp f7' hadd h4
  linarith

-- from O38Pencil.basic_facets
theorem basic_facets_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) {h : ℝ} (hh : In1 x h) (d1 d2 : ℝ³) :
    LN F (Zv x h) d1 d2 0 ∧ LN F (Zv x h) d1 d2 1 ∧ LN F (Zv x h) d1 d2 5 ∧ LP F (Zv x h) d1 d2 7 := by
  have hO : OB1 x := (h38_dom hF).1
  exact ⟨ln_neg F (F0_neg F hO hh), ln_neg F (F1_neg F hO hh), ln_neg F (F5_neg F hh),
    lp_pos F (F7_pos_w F hF hh)⟩

-- from O38Pencil.min45
theorem min45_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) {h : ℝ} (hh : In1 x h) :
    ⟪x 4 - x 1, Zv x h⟫ < ⟪x 3 - x 1, Zv x h⟫ ∨ ⟪x 5 - x 1, Zv x h⟫ < ⟪x 3 - x 1, Zv x h⟫ := by
  have hCR := h38_dom hF
  have hst : 1 < s + t := (Minimality.T24.chamber24_of_hole hCR).hst
  have hs := h38_hs hF
  have ht := h38_ht hF
  have hx3 := h38_hx3 hF
  have e : ⟪x 3 - x 0, Zv x h⟫ = s * ⟪x 4 - x 0, Zv x h⟫ + t * ⟪x 5 - x 0, Zv x h⟫ := by
    rw [hx3, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rw [zdiff h 3 0, zdiff h 4 0, zdiff h 5 0, (dz_vals F h).1] at e
  have h3 := dz3_gt F hh
  by_contra hc
  push Not at hc
  have h0 := hh.2.2
  nlinarith [mul_nonneg hs.le (sub_nonneg.2 hc.1), mul_nonneg ht.le (sub_nonneg.2 hc.2),
    mul_pos (sub_pos.2 hst) (show 0 < ⟪x 3 - x 1, Zv x h⟫ - h by linarith)]

-- from O38Pencil.dn3_false
theorem dn3_false_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) {h : ℝ} (hh : In1 x h) (hH : Hh x < h)
    (hF2 : Fv F 2 h < 0) (h3 : LN F (Zv x h) (x 2 - x 6) (F.N 3) 3) : False := by
  have hCR := h38_dom hF
  have hnl := h38_hnl hF
  have hfc : ¬ T24.Z0.FacetCellF F := hCR.2.1.1.2.1
  obtain ⟨v0, v2, v6⟩ := dz_vals F h
  have z3 := dz3_gt F hh
  have p7 : 0 < Fv F 7 h := F7_pos_w F hF hh
  have hO : OB1 x := hCR.1
  have hz5 : 1 < ⟪x 5 - x 1, Zv x h⟫ := by rw [zdepth F h 5]; exact (Hlt_iff F h).1 hH
  obtain ⟨n0, n1, n5, u7⟩ := basic_facets_w F hF hh (x 2 - x 6) (F.N 3)
  have n2 : LN F (Zv x h) (x 2 - x 6) (F.N 3) 2 := ln_neg F hF2
  have l62 := lt_tie h (Zv x h) (x 2 - x 6) (F.N 3) rfl 6 2 (by rw [v6, v2]) (d1_pos F)
  have l25 := lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 2 5 (by rw [v2]; exact hz5)
  have l63 := lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 6 3 (by rw [v6]; exact z3)
  have l23 := lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 2 3 (by rw [v2]; exact z3)
  have l06 := lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 0 6 (by rw [v0, v6]; exact hh.2.2)
  have l05 := lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 0 5 (by rw [v0]; linarith [hh.2.2])
  have l45 : LexLt3 (zt x (Zv x h) (x 2 - x 6) (F.N 3) 4) (zt x (Zv x h) (x 2 - x 6) (F.N 3) 3) ∨
      LexLt3 (zt x (Zv x h) (x 2 - x 6) (F.N 3) 5) (zt x (Zv x h) (x 2 - x 6) (F.N 3) 3) := by
    rcases min45_w F hF hh with hm | hm
    · exact Or.inl (lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 4 3 hm)
    · exact Or.inr (lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 5 3 hm)
  by_cases h4 : 0 < Fv F 4 h
  · have h8 := F8_pos_of_F4_w F hF hh h4.le
    have u4 : LP F (Zv x h) (x 2 - x 6) (F.N 3) 4 := lp_pos F h4
    have u8 : LP F (Zv x h) (x 2 - x 6) (F.N 3) 8 := lp_pos F h8
    by_cases h6 : 0 ≤ Fv F 6 h
    · exact hnl (rC F (Zv x h) (x 2 - x 6) (F.N 3) u4 (lpA F h6 (tie6 F)) u7 u8 n0 n1 n2 h3 n5 l06 l62 l25 l45)
    · exact hnl (rE F (Zv x h) (x 2 - x 6) (F.N 3) u4 u7 u8 n0 n1 n2 h3 n5 (ln_neg F (not_le.1 h6)) l06 l62 l23)
  · have n4 : LN F (Zv x h) (x 2 - x 6) (F.N 3) 4 := lnA F (not_lt.1 h4) (tie4 F)
    by_cases h6 : 0 ≤ Fv F 6 h
    · have u6 : LP F (Zv x h) (x 2 - x 6) (F.N 3) 6 := lpA F h6 (tie6 F)
      by_cases h8 : 0 < Fv F 8 h
      · exact hnl (rB F (Zv x h) (x 2 - x 6) (F.N 3) u6 u7 (lp_pos F h8) n0 n1 n2 h3 n4 n5 l62 l25 l45)
      · exact hnl (rA F (Zv x h) (x 2 - x 6) (F.N 3) u6 u7 n0 n1 n2 h3 n4 n5 (lnA F (not_lt.1 h8) (tie8 F)) l62 l25 l63)
    · have n6 : LN F (Zv x h) (x 2 - x 6) (F.N 3) 6 := ln_neg F (not_le.1 h6)
      by_cases h8 : 0 < Fv F 8 h
      · exact hnl (rD F (Zv x h) (x 2 - x 6) (F.N 3) u7 (lp_pos F h8) n0 n1 n2 h3 n4 n5 n6 l62 l23)
      · exact hfc (facetCell_76 F (Zv x h) (x 2 - x 6) p7 (F5_neg F hh) (not_le.1 h6) (not_lt.1 h8) (tie8 F))

-- from O38Pencil.up3_up4_false
theorem up3_up4_false_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) {h : ℝ} (hh : In1 x h) (hH : Hh x < h)
    (hF2 : Fv F 2 h < 0) (u3 : LP F (Zv x h) (x 2 - x 6) (F.N 3) 3) (h4 : 0 < Fv F 4 h) : False := by
  have hCR := h38_dom hF
  have hnl := h38_hnl hF
  have hfc : ¬ T24.Z0.FacetCellF F := hCR.2.1.1.2.1
  obtain ⟨v0, v2, v6⟩ := dz_vals F h
  have z3 := dz3_gt F hh
  have p7 : 0 < Fv F 7 h := F7_pos_w F hF hh
  have hO : OB1 x := hCR.1
  have hz5 : 1 < ⟪x 5 - x 1, Zv x h⟫ := by rw [zdepth F h 5]; exact (Hlt_iff F h).1 hH
  obtain ⟨n0, n1, n5, u7⟩ := basic_facets_w F hF hh (x 2 - x 6) (F.N 3)
  have n2 : LN F (Zv x h) (x 2 - x 6) (F.N 3) 2 := ln_neg F hF2
  have l62 := lt_tie h (Zv x h) (x 2 - x 6) (F.N 3) rfl 6 2 (by rw [v6, v2]) (d1_pos F)
  have l25 := lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 2 5 (by rw [v2]; exact hz5)
  have l63 := lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 6 3 (by rw [v6]; exact z3)
  have l23 := lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 2 3 (by rw [v2]; exact z3)
  have l06 := lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 0 6 (by rw [v0, v6]; exact hh.2.2)
  have l05 := lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 0 5 (by rw [v0]; linarith [hh.2.2])
  have l45 : LexLt3 (zt x (Zv x h) (x 2 - x 6) (F.N 3) 4) (zt x (Zv x h) (x 2 - x 6) (F.N 3) 3) ∨
      LexLt3 (zt x (Zv x h) (x 2 - x 6) (F.N 3) 5) (zt x (Zv x h) (x 2 - x 6) (F.N 3) 3) := by
    rcases min45_w F hF hh with hm | hm
    · exact Or.inl (lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 4 3 hm)
    · exact Or.inr (lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 5 3 hm)
  have h8 := F8_pos_of_F4_w F hF hh h4.le
  have u4 : LP F (Zv x h) (x 2 - x 6) (F.N 3) 4 := lp_pos F h4
  have u8 : LP F (Zv x h) (x 2 - x 6) (F.N 3) 8 := lp_pos F h8
  by_cases h6 : 0 ≤ Fv F 6 h
  · exact hnl (rF F (Zv x h) (x 2 - x 6) (F.N 3) u3 u4 (lpA F h6 (tie6 F)) u7 u8 n0 n1 n2 n5 l06 l62 l25)
  · exact hnl (rG F (Zv x h) (x 2 - x 6) (F.N 3) u3 u4 u7 u8 n0 n1 n2 n5 (ln_neg F (not_le.1 h6)) l05 l06 l62 l23)

-- from O38Pencil.up3_dn4_false
theorem up3_dn4_false_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) {h : ℝ} (hh : In1 x h) (hH : Hh x < h)
    (hF2 : Fv F 2 h < 0) (u3 : LP F (Zv x h) (x 2 - x 6) (F.N 3) 3) (h4 : Fv F 4 h ≤ 0) (h8 : 0 < Fv F 8 h)
    (hD4 : Yf x 4 0 * h + Yf x 4 1 + Yf x 4 2 < 1) : False := by
  have hCR := h38_dom hF
  have hnl := h38_hnl hF
  have hfc : ¬ T24.Z0.FacetCellF F := hCR.2.1.1.2.1
  obtain ⟨v0, v2, v6⟩ := dz_vals F h
  have z3 := dz3_gt F hh
  have p7 : 0 < Fv F 7 h := F7_pos_w F hF hh
  have hO : OB1 x := hCR.1
  have hz5 : 1 < ⟪x 5 - x 1, Zv x h⟫ := by rw [zdepth F h 5]; exact (Hlt_iff F h).1 hH
  obtain ⟨n0, n1, n5, u7⟩ := basic_facets_w F hF hh (x 2 - x 6) (F.N 3)
  have n2 : LN F (Zv x h) (x 2 - x 6) (F.N 3) 2 := ln_neg F hF2
  have l62 := lt_tie h (Zv x h) (x 2 - x 6) (F.N 3) rfl 6 2 (by rw [v6, v2]) (d1_pos F)
  have l25 := lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 2 5 (by rw [v2]; exact hz5)
  have l63 := lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 6 3 (by rw [v6]; exact z3)
  have l23 := lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 2 3 (by rw [v2]; exact z3)
  have l06 := lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 0 6 (by rw [v0, v6]; exact hh.2.2)
  have l05 := lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 0 5 (by rw [v0]; linarith [hh.2.2])
  have l45 : LexLt3 (zt x (Zv x h) (x 2 - x 6) (F.N 3) 4) (zt x (Zv x h) (x 2 - x 6) (F.N 3) 3) ∨
      LexLt3 (zt x (Zv x h) (x 2 - x 6) (F.N 3) 5) (zt x (Zv x h) (x 2 - x 6) (F.N 3) 3) := by
    rcases min45_w F hF hh with hm | hm
    · exact Or.inl (lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 4 3 hm)
    · exact Or.inr (lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 5 3 hm)
  have n4 : LN F (Zv x h) (x 2 - x 6) (F.N 3) 4 := lnA F h4 (tie4 F)
  have u8 : LP F (Zv x h) (x 2 - x 6) (F.N 3) 8 := lp_pos F h8
  have l46 := lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 4 6 (by rw [v6, zdepth F h 4]; exact hD4)
  by_cases h6 : 0 ≤ Fv F 6 h
  · exact hnl (rH F (Zv x h) (x 2 - x 6) (F.N 3) u3 (lpA F h6 (tie6 F)) u7 u8 n0 n1 n2 n4 n5 l46 l62 l25)
  · exact hnl (rI F (Zv x h) (x 2 - x 6) (F.N 3) u3 u7 u8 n0 n1 n2 n4 n5 (ln_neg F (not_le.1 h6)) l05 l46 l62 l23)

-- from O38Pencil.stmt6
theorem stmt6_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) {h : ℝ} (hh : In1 x h) (hH : Hh x < h)
    (hF2 : Fv F 2 h < 0) :
    0 ≤ Fv F 3 h ∧ Fv F 4 h ≤ 0 ∧ (Fv F 8 h ≤ 0 ∨ 1 ≤ Yf x 4 0 * h + Yf x 4 1 + Yf x 4 2) := by
  have c3 : 0 ≤ Fv F 3 h := by
    by_contra hc
    exact dn3_false_w F hF hh hH hF2 (ln_neg F (not_le.1 hc))
  have c4 : Fv F 4 h ≤ 0 := by
    by_contra hc
    rcases lex3 F (Zv x h) (x 2 - x 6) with h3 | h3
    · exact up3_up4_false_w F hF hh hH hF2 h3 (not_le.1 hc)
    · exact dn3_false_w F hF hh hH hF2 h3
  refine ⟨c3, c4, ?_⟩
  by_contra hc
  push Not at hc
  rcases lex3 F (Zv x h) (x 2 - x 6) with h3 | h3
  · exact up3_dn4_false_w F hF hh hH hF2 h3 c4 hc.1 hc.2
  · exact dn3_false_w F hF hh hH hF2 h3

-- from O38Pencil.stmt7
theorem stmt7_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) {h : ℝ} (hh : In1 x h) (hH : h < Hh x)
    (hF2 : Fv F 2 h < 0) (hF6 : 0 < Fv F 6 h) (h8 : h < Yf x 5 0 * h + Yf x 5 1 + Yf x 5 2) :
    Fv F 3 h ≤ 0 := by
  by_contra hc
  have hF3 := not_le.1 hc
  have hnl := h38_hnl hF
  obtain ⟨v0, v2, v6⟩ := dz_vals F h
  have z3 := dz3_gt F hh
  have p7 : 0 < Fv F 7 h := F7_pos_w F hF hh
  have hz5 : ⟪x 5 - x 1, Zv x h⟫ < 1 := by rw [zdepth F h 5]; exact (lt_Hh_iff F h).1 hH
  obtain ⟨n0, n1, n5, u7⟩ := basic_facets_w F hF hh (x 6 - x 2) (x 6 - x 2)
  have n2 : LN F (Zv x h) (x 6 - x 2) (x 6 - x 2) 2 := ln_neg F hF2
  have u3 : LP F (Zv x h) (x 6 - x 2) (x 6 - x 2) 3 := lp_pos F hF3
  have u6 : LP F (Zv x h) (x 6 - x 2) (x 6 - x 2) 6 := lp_pos F hF6
  have l26 := lt_tie h (Zv x h) (x 6 - x 2) (x 6 - x 2) rfl 2 6 (by rw [v6, v2]) (d1_pos' F)
  have l52 := lt_strict h (Zv x h) (x 6 - x 2) (x 6 - x 2) rfl 5 2 (by rw [v2]; exact hz5)
  have l63 := lt_strict h (Zv x h) (x 6 - x 2) (x 6 - x 2) rfl 6 3 (by rw [v6]; exact z3)
  have l05 := lt_strict h (Zv x h) (x 6 - x 2) (x 6 - x 2) rfl 0 5 (by rw [v0, zdepth F h 5]; exact h8)
  by_cases h4 : 0 ≤ Fv F 4 h
  · have h8' := F8_pos_of_F4_w F hF hh h4
    exact hnl (rF7 F (Zv x h) (x 6 - x 2) (x 6 - x 2) u3 (lpA F h4 (tie4' F)) u6 u7 (lp_pos F h8') n0 n1 n2 n5 l05 l52 l26)
  · have n4 : LN F (Zv x h) (x 6 - x 2) (x 6 - x 2) 4 := ln_neg F (not_le.1 h4)
    by_cases h8' : 0 ≤ Fv F 8 h
    · exact hnl (rH7 F (Zv x h) (x 6 - x 2) (x 6 - x 2) u3 u6 u7 (lpA F h8' (tie8' F)) n0 n1 n2 n4 n5 l05 l52 l26)
    · exact hnl (rJ F (Zv x h) (x 6 - x 2) (x 6 - x 2) u3 u6 u7 n0 n1 n2 n4 n5 (ln_neg F (not_le.1 h8')) l05 l52 l26 l63)

-- from O38Pencil.K_neg
theorem K_neg_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (h5 : R5 x < 1) (hF6 : Fv F 6 (Hh x) ≤ 0) : Kc F < 0 := by
  by_contra hK
  push Not at hK
  have hO : OB1 x := (h38_dom hF).1
  have hI := In1_Hh_h F hF h5
  have hα := aZ_pos F hI.1
  have hβ := bZ_pos F hO hI.1
  have f7 := F7_pos_w F hF hI
  rw [F7_eq] at f7
  have f7' := pos_of_mul_pos_right f7 (c7_pos F).le
  rw [Fv6_eq] at hF6
  have := pure1 (p_pos F) (w_mul_p F) (h38_hq hF) hK (Kc_lt F) (Kc_eqs F).1 hα hβ f7'
  nlinarith [mul_pos (c6_pos F) this]

-- from O38Pencil.subB_holds'
theorem subB_holds'_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (h5 : R5 x < 1) (hF6 : Fv F 6 (Hh x) ≤ 0) :
    Yf x 3 1 = 1 ∧ Yf x 5 1 < 1 ∧ omega3 x < 1 ∧ gI x ≤ gK x := by
  have hCR := h38_dom hF
  have hO : OB1 x := hCR.1
  have hI := In1_Hh_h F hF h5
  have hK := K_neg_w F hF h5 hF6
  have hp := p_pos F
  have hwp := w_mul_p F
  have hq := h38_hq hF
  have hr := h38_hr hF
  have hw := w_pos hCR
  obtain ⟨eq1, eq2⟩ := Kc_eqs F
  have s7 := sev5 F
  obtain ⟨hd, he, hf⟩ := yf_pos' F 5 (by decide)
  have hmain : (Yf x 3 2 * Yf x 5 0 - Yf x 3 0 * Yf x 5 2) * Kc F =
      Yf x 5 0 * (1 - Yf x 3 1) - Yf x 3 0 * (1 - Yf x 5 1) := by
    linear_combination Yf x 5 0 * eq1 - Yf x 3 0 * eq2
  have hrd : 0 < Yf x 3 2 * Yf x 5 0 - Yf x 3 0 * Yf x 5 2 := by
    have h1 : (Yf x 3 2 * Yf x 5 0 - Yf x 3 0 * Yf x 5 2) * (1 - Kc F) =
        Yf x 3 0 * (omega3 x * Yf x 5 0 - Yf x 5 1 - Yf x 5 2 + 1) := by
      linear_combination (-1) * hmain + (-Yf x 5 0) * hwp
    have h2 : 0 < Yf x 3 0 * (omega3 x * Yf x 5 0 - Yf x 5 1 - Yf x 5 2 + 1) :=
      mul_pos hp (by linarith)
    rw [← h1] at h2
    exact pos_of_mul_pos_left h2 (sub_pos.2 (Kc_lt F)).le
  have hneg : Yf x 5 0 * (1 - Yf x 3 1) - Yf x 3 0 * (1 - Yf x 5 1) < 0 := by
    rw [← hmain]; exact mul_neg_of_pos_of_neg hrd hK
  have hq1 : Yf x 3 1 = 1 := by
    by_contra hne
    have hlt : Yf x 3 1 < 1 := lt_of_le_of_ne hq hne
    have := mirror_cut_h F hF hlt
    linarith
  have he1 : Yf x 5 1 < 1 := by
    rw [hq1] at hneg
    nlinarith
  have hL : Lc F = -omega3 x * Kc F := by
    rw [hq1] at eq1
    have : Yf x 3 0 * (Lc F - (-omega3 x * Kc F)) = 0 := by linear_combination eq1 + Kc F * hwp + Kc F * hq1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hp.ne'
    · linarith
  have hLpos : 0 < Lc F := by rw [hL]; nlinarith
  have hbox' : omega3 x * (gX x + gI x) ≤ gG x + gI x := by
    have hbox := hF.hD
    have g00 : Gm x 0 0 = gG x := rfl
    have g01 : Gm x 0 1 = -gI x := by simp only [gI, neg_neg]; rfl
    have g11 : Gm x 1 1 = gX x := rfl
    rw [g00, g01, g11] at hbox
    linarith
  have hgj := crownj_pure hw hwp hq hr (hcrown_of_h F hF) (hu_pos F hO)
  have hmir : gG x + gJ x ≤ omega3 x * (gY x + gJ x) := by
    have := (mirror_rows hCR hq).1
    simp only [gG, gJ, gY]; linarith
  refine ⟨hq1, he1, ?_, ?_⟩
  · by_contra hw1
    push Not at hw1
    obtain ⟨hX, hj⟩ := pure3_w hw1 (gI_nn hO) (gK_nn hO) hmir hbox' hgj
    obtain ⟨-, r2, r3⟩ := gram_rows F (Hh x)
    have hpos := pure2 hw1 (gI_nn hO) (gK_nn hO) (gY_pos F) r2 r3 hX hj (aZ_pos F hI.1) (bZ_pos F hO hI.1) hK hL
      (Lc_lt F)
    have := Fv6_eq F (Hh x)
    nlinarith [mul_pos (c6_pos F) hpos]
  · by_contra hik
    push Not at hik
    have hik' : ⟪x 0 - x 1, x 2 - x 1⟫ < ⟪x 2 - x 1, x 6 - x 1⟫ := by simp only [gI, gK] at hik; linarith
    have hc6 := c6_pos F
    have d6 : F.f 6 (x 6) - F.f 6 (x 1) < 0 := aux_pos_div hc6 hK
    have d0 : 0 < F.f 6 (x 0) - F.f 6 (x 1) := (div_pos_iff_of_pos_right hc6).1 hLpos
    exact h38_hnl hF (gate23_w hF hik' (by linarith))

-- from O38SubC.tilt_false
theorem tilt_false_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) {h : ℝ} (hI : In1 x h)
    (hH : Yf x 5 0 * h + Yf x 5 1 + Yf x 5 2 = 1)
    (hF2 : Fv F 2 h < 0) (hF6 : 0 < Fv F 6 h) (hF3 : Fv F 3 h = 0)
    (T : ℝ³) (h1 : 0 < ⟪x 5 - x 2, T⟫) (h2 : 0 < ⟪x 2 - x 6, T⟫) (h3 : ⟪F.N 3, T⟫ < 0) : False := by
  have hnl := h38_hnl hF
  obtain ⟨v0, v2, v6⟩ := dz_vals F h
  have z3 := dz3_gt F hI
  have p7 : 0 < Fv F 7 h := F7_pos_w F hF hI
  have hz5 : ⟪x 5 - x 1, Zv x h⟫ = 1 := by rw [zdepth F h 5]; exact hH
  have hm45 := min45_w F hF hI
  have e3 : ⟪F.N 3, Zv x h⟫ = 0 := hF3
  have bas : ∀ d2 : ℝ³, LN F (Zv x h) T d2 0 ∧ LN F (Zv x h) T d2 1 ∧ LN F (Zv x h) T d2 5 ∧
      LP F (Zv x h) T d2 7 := fun d2 => basic_facets_w F hF hI T d2
  have n2 : ∀ d2 : ℝ³, LN F (Zv x h) T d2 2 := fun d2 => ln_neg F hF2
  have n3 : ∀ d2 : ℝ³, LN F (Zv x h) T d2 3 := fun d2 => ln_tie F e3 h3
  have u6 : ∀ d2 : ℝ³, LP F (Zv x h) T d2 6 := fun d2 => lp_pos F hF6
  have l62 : ∀ d2 : ℝ³, LexLt3 (zt x (Zv x h) T d2 6) (zt x (Zv x h) T d2 2) := fun d2 =>
    lt_tie h (Zv x h) T d2 rfl 6 2 (by rw [v6, v2]) h2
  have l25 : ∀ d2 : ℝ³, LexLt3 (zt x (Zv x h) T d2 2) (zt x (Zv x h) T d2 5) := fun d2 =>
    lt_tie h (Zv x h) T d2 rfl 2 5 (by rw [v2, hz5]) h1
  have l63 : ∀ d2 : ℝ³, LexLt3 (zt x (Zv x h) T d2 6) (zt x (Zv x h) T d2 3) := fun d2 =>
    lt_strict h (Zv x h) T d2 rfl 6 3 (by rw [v6]; exact z3)
  have l06 : ∀ d2 : ℝ³, LexLt3 (zt x (Zv x h) T d2 0) (zt x (Zv x h) T d2 6) := fun d2 =>
    lt_strict h (Zv x h) T d2 rfl 0 6 (by rw [v0, v6]; exact hI.2.2)
  have l45 : ∀ d2 : ℝ³, LexLt3 (zt x (Zv x h) T d2 4) (zt x (Zv x h) T d2 3) ∨
      LexLt3 (zt x (Zv x h) T d2 5) (zt x (Zv x h) T d2 3) := fun d2 => by
    rcases hm45 with hm | hm
    · exact Or.inl (lt_strict h (Zv x h) T d2 rfl 4 3 hm)
    · exact Or.inr (lt_strict h (Zv x h) T d2 rfl 5 3 hm)
  have up4 : ∀ d2 : ℝ³, 0 ≤ Fv F 4 h → LP F (Zv x h) T d2 4 → False := by
    intro d2 h4 u4
    have h8 := F8_pos_of_F4_w F hF hI h4
    exact hnl (rC F (Zv x h) T d2 u4 (u6 d2) (bas d2).2.2.2 (lp_pos F h8) (bas d2).1 (bas d2).2.1
      (n2 d2) (n3 d2) (bas d2).2.2.1 (l06 d2) (l62 d2) (l25 d2) (l45 d2))
  have dn4 : LN F (Zv x h) T (F.N 8) 4 → False := by
    intro n4
    rcases lexT F 8 (Zv x h) T with u8 | n8
    · exact hnl (rB F (Zv x h) T (F.N 8) (u6 _) (bas _).2.2.2 u8 (bas _).1 (bas _).2.1 (n2 _) (n3 _)
        n4 (bas _).2.2.1 (l62 _) (l25 _) (l45 _))
    · exact hnl (rA F (Zv x h) T (F.N 8) (u6 _) (bas _).2.2.2 (bas _).1 (bas _).2.1 (n2 _) (n3 _)
        n4 (bas _).2.2.1 n8 (l62 _) (l25 _) (l63 _))
  rcases lt_trichotomy (Fv F 4 h) 0 with h4 | h4 | h4
  · exact dn4 (ln_neg F h4)
  · have e4 : ⟪F.N 4, Zv x h⟫ = 0 := h4
    rcases lt_trichotomy ⟪F.N 4, T⟫ 0 with c | c | c
    · exact dn4 (ln_tie F e4 c)
    · exact up4 (F.N 4) h4.ge (Or.inr ⟨e4, Or.inr ⟨c, real_inner_self_pos.2 (N_ne_zero F 4)⟩⟩)
    · exact up4 (F.N 8) h4.ge (lp_tie F e4 c)
  · exact up4 (F.N 8) h4.le (lp_pos F h4)

-- from O38SubC.subC_Q
theorem subC_Q_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hI : In1 x (Hh x))
    (hH : Yf x 5 0 * Hh x + Yf x 5 1 + Yf x 5 2 = 1)
    (hF2 : Fv F 2 (Hh x) < 0) (hF6 : 0 < Fv F 6 (Hh x)) (hF3 : Fv F 3 (Hh x) = 0) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ F.N 3 = u • (x 5 - x 2) + v • (x 2 - x 6) := by
  have hinj := Minimality.H24.SAT.inj_of_fac F
  -- the plane of `Z(H)`
  have hz5 : ⟪x 5 - x 1, Zv x (Hh x)⟫ = 1 := by rw [zdepth F (Hh x) 5]; exact hH
  obtain ⟨v0, v2, v6⟩ := dz_vals F (Hh x)
  have hZ : Zv x (Hh x) ≠ 0 := by
    intro h; rw [h, inner_zero_right] at v2; exact one_ne_zero v2.symm
  have hper1 : ⟪x 5 - x 2, Zv x (Hh x)⟫ = 0 := by
    rw [zdiff (Hh x) 5 2, hz5, v2]; ring
  have hper2 : ⟪x 2 - x 6, Zv x (Hh x)⟫ = 0 := by
    rw [zdiff (Hh x) 2 6, v2, v6]; ring
  have hli : LinearIndependent ℝ ![x 5 - x 2, x 2 - x 6] := by
    rw [LinearIndependent.pair_iff]
    intro α β hαβ
    have h7 : ⟪F.N 7, α • (x 5 - x 2) + β • (x 2 - x 6)⟫ = 0 := by rw [hαβ, inner_zero_right]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub, F.inner_sub,
      F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at h7
    have hneg := F.neg 7 5 (by decide)
    have hα : α = 0 := by
      have : α * F.f 7 (x 5) = 0 := by linear_combination h7
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hneg.ne
    subst hα
    refine ⟨rfl, ?_⟩
    simp only [zero_smul, zero_add] at hαβ
    rcases smul_eq_zero.1 hαβ with h | h
    · exact h
    · exact absurd (sub_eq_zero.1 h) (hinj.ne (by decide))
  obtain ⟨u, v, hQ⟩ := span_of_perp (Zv x (Hh x)) (x 5 - x 2) (x 2 - x 6) (F.N 3) hZ hper1 hper2 hF3 hli
  have huv : 0 ≤ u ∧ 0 ≤ v := by
    by_contra hn
    have hn' : u < 0 ∨ v < 0 := by
      by_contra h'; push Not at h'; exact hn h'
    obtain ⟨e1, e2, he1, he2, hlt⟩ := neg_eps u v hn'
    obtain ⟨T, hT1, hT2⟩ := tilt_exists_dot _ _ hli e1 e2
    refine tilt_false_w F hF hI hH hF2 hF6 hF3 T (by rw [hT1]; exact he1) (by rw [hT2]; exact he2) ?_
    rw [hQ, inner_add_left, real_inner_smul_left, real_inner_smul_left, hT1, hT2]
    exact hlt
  exact ⟨u, v, huv.1, huv.2, hQ⟩

-- from O38SubC.subC_ME
theorem subC_ME_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) {u v : ℝ} (hv : 0 ≤ v)
    (hQ : F.N 3 = u • (x 5 - x 2) + v • (x 2 - x 6)) :
    ⟪x 4 - x 0, x 2 - x 0⟫ ≤ 0 ∧ ⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0 := by
  have hCR := h38_dom hF
  have hO : OB1 x := hCR.1
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hws : 0 < ⟪F.N 3, Wn x⟫ ∧ ⟪F.N 8, Wn x⟫ ≤ 0 := ⟨hF.ws3, hF.ws⟩
  have hWne : Wn x ≠ 0 := by
    intro h; have := hws.1; rw [h, inner_zero_right] at this; exact lt_irrefl _ this
  have hEne : x 2 - x 0 ≠ 0 := sub_ne_zero.2 (hinj.ne (by decide))
  have hN2ne := N_ne_zero F 2
  obtain ⟨hA, hB, -, -⟩ := v012_pos_of_ob1 F hO
  obtain ⟨d0, d2, -, -, -, -⟩ := depth_all F hO
  have hEW : ⟪x 2 - x 0, Wn x⟫ = 0 := by
    rw [show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) by abel, inner_sub_left, d0, d2]; ring
  have hEN2 : ⟪x 2 - x 0, F.N 2⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub, F.zero 2 2 (by decide), F.zero 2 0 (by decide)]; ring
  have hWN2 : ⟪Wn x, F.N 2⟫ = 0 := by
    rw [real_inner_comm, inner_Wn F 2, n2_V025_zero F, mul_zero]
  have hMW : ⟪x 4 - x 0, Wn x⟫ ≤ 0 := hF.mW
  have hMQ : ⟪x 4 - x 0, F.N 3⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  have hQE : ⟪F.N 3, x 2 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide)]; have := F.neg 3 2 (by decide); linarith
  have hMN2 : ⟪x 4 - x 0, F.N 2⟫ < 0 := by
    rw [real_inner_comm, F.inner_sub, F.zero 2 0 (by decide)]; have := F.neg 2 4 (by decide); linarith
  have hQN2 : 0 ≤ ⟪F.N 3, F.N 2⟫ := by
    have ha : ⟪x 5 - x 2, F.N 2⟫ = 0 := by
      rw [real_inner_comm, F.inner_sub, F.zero 2 5 (by decide), F.zero 2 2 (by decide)]; ring
    have hb : 0 < ⟪x 2 - x 6, F.N 2⟫ := by
      rw [real_inner_comm, F.inner_sub, F.zero 2 2 (by decide)]; have := F.neg 2 6 (by decide); linarith
    rw [hQ, inner_add_left, real_inner_smul_left, real_inner_smul_left, ha]
    nlinarith [mul_nonneg hv hb.le]
  have hEE : 0 < ⟪x 2 - x 0, x 2 - x 0⟫ := real_inner_self_pos.2 hEne
  have hWW : 0 < ⟪Wn x, Wn x⟫ := real_inner_self_pos.2 hWne
  have hNN2 : 0 < ⟪F.N 2, F.N 2⟫ := real_inner_self_pos.2 hN2ne
  have hME : ⟪x 4 - x 0, x 2 - x 0⟫ ≤ 0 := by
    have key := orth3_inner (x 2 - x 0) (Wn x) (F.N 2) (x 4 - x 0) (F.N 3) hEne hWne hN2ne hEW hEN2 hWN2
    rw [hMQ] at key
    by_contra hc
    push Not at hc
    have t1 : ⟪x 4 - x 0, x 2 - x 0⟫ * ⟪F.N 3, x 2 - x 0⟫ / ⟪x 2 - x 0, x 2 - x 0⟫ < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc hQE) hEE
    have t2 : ⟪x 4 - x 0, Wn x⟫ * ⟪F.N 3, Wn x⟫ / ⟪Wn x, Wn x⟫ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [hws.1]) hWW.le
    have t3 : ⟪x 4 - x 0, F.N 2⟫ * ⟪F.N 3, F.N 2⟫ / ⟪F.N 2, F.N 2⟫ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith) hNN2.le
    linarith
  have hMN : ⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0 := by
    have key := orth3_inner (x 2 - x 0) (Wn x) (F.N 2) (x 4 - x 0) (x 5 - x 0) hEne hWne hN2ne hEW hEN2 hWN2
    have nE : 0 < ⟪x 5 - x 0, x 2 - x 0⟫ := by rw [real_inner_comm]; exact h38_hb2 hF
    have nW : 0 < ⟪x 5 - x 0, Wn x⟫ := by
      rw [NW_eq F hO]; exact mul_pos (yf52_pos' F) hWW
    have nN2 : ⟪x 5 - x 0, F.N 2⟫ = 0 := by
      rw [real_inner_comm, F.inner_sub, F.zero 2 5 (by decide), F.zero 2 0 (by decide)]; ring
    rw [nN2] at key
    have t1 : ⟪x 4 - x 0, x 2 - x 0⟫ * ⟪x 5 - x 0, x 2 - x 0⟫ / ⟪x 2 - x 0, x 2 - x 0⟫ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith) hEE.le
    have t2 : ⟪x 4 - x 0, Wn x⟫ * ⟪x 5 - x 0, Wn x⟫ / ⟪Wn x, Wn x⟫ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith) hWW.le
    rw [key]
    simp only [mul_zero, zero_div, add_zero]
    linarith
  exact ⟨hME, hMN⟩

-- from A36b.tilt2_false
theorem tilt2_false_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) {h : ℝ} (hI : In1 x h)
    (hH : Yf x 5 0 * h + Yf x 5 1 + Yf x 5 2 = 1)
    (hF2 : Fv F 2 h < 0) (hF6 : 0 < Fv F 6 h) (hF3 : Fv F 3 h = 0) (hF4 : Fv F 4 h < 0)
    (hz4 : 1 < ⟪x 4 - x 1, Zv x h⟫)
    (T : ℝ³) (h1 : 0 < ⟪x 5 - x 2, T⟫) (h2 : ⟪x 2 - x 6, T⟫ < 0) (h3 : ⟪F.N 3, T⟫ < 0) : False := by
  have hnl := h38_hnl hF
  obtain ⟨v0, v2, v6⟩ := dz_vals F h
  have z3 := dz3_gt F hI
  have hz5 : ⟪x 5 - x 1, Zv x h⟫ = 1 := by rw [zdepth F h 5]; exact hH
  have e3 : ⟪F.N 3, Zv x h⟫ = 0 := hF3
  have bas := fun d2 : ℝ³ => basic_facets_w F hF hI T d2
  have hd2 : LN F (Zv x h) T (F.N 8) 2 := ln_neg F hF2
  have hd3 : LN F (Zv x h) T (F.N 8) 3 := ln_tie F e3 h3
  have hd4 : LN F (Zv x h) T (F.N 8) 4 := ln_neg F hF4
  have hu6 : LP F (Zv x h) T (F.N 8) 6 := lp_pos F hF6
  have l25 := lt_tie h (Zv x h) T (F.N 8) rfl 2 5 (by rw [v2, hz5]) h1
  have l26 := lt_tie h (Zv x h) T (F.N 8) rfl 2 6 (by rw [v2, v6]) (by
    have : ⟪x 6 - x 2, T⟫ = -⟪x 2 - x 6, T⟫ := by rw [← inner_neg_left]; congr 1; abel
    linarith)
  have l53 := lt_strict h (Zv x h) T (F.N 8) rfl 5 3 (by rw [hz5]; exact z3)
  have l63 := lt_strict h (Zv x h) T (F.N 8) rfl 6 3 (by rw [v6]; exact z3)
  have l64 := lt_strict h (Zv x h) T (F.N 8) rfl 6 4 (by rw [v6]; exact hz4)
  obtain ⟨hd0, hd1, hd5, hu7⟩ := bas (F.N 8)
  rcases lexT F 8 (Zv x h) T with u8 | n8
  · exact hnl (rB' F (Zv x h) T (F.N 8) hu6 hu7 u8 hd0 hd1 hd2 hd3 hd4 hd5 l25 l53 l26 l64)
  · exact hnl (rA' F (Zv x h) T (F.N 8) hu6 hu7 hd0 hd1 hd2 hd3 hd4 hd5 n8 l25 l26 (Or.inl l53))

-- from A36b.f4_neg
theorem f4_neg_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x)
    (h5 : R5 x < 1) (hF3 : Fv F 3 (Hh x) = 0) (hME : ⟪x 4 - x 0, x 2 - x 0⟫ ≤ 0) :
    Fv F 4 (Hh x) < 0 := by
  have hCR := h38_dom hF
  have hO1 : OB1 x := hCR.1
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hI := In1_Hh_h F hF h5
  have hF2 := f2H_neg_h F hF hO
  have hle : Fv F 4 (Hh x) ≤ 0 := by
    have hS : IsOpen {h | In1 x h ∧ Fv F 2 h < 0} :=
      (In1_open x).inter (isOpen_lt (Fv_cont F 2) continuous_const)
    have e0 : ∀ᶠ h in 𝓝 (Hh x), (In1 x h ∧ Fv F 2 h < 0) := hS.mem_nhds ⟨hI, hF2⟩
    have ev : ∀ᶠ h in 𝓝[>] (Hh x), (In1 x h ∧ Fv F 2 h < 0) ∧ Hh x < h :=
      (eventually_nhdsWithin_of_eventually_nhds e0).and self_mem_nhdsWithin
    have hT : Tendsto (Fv F 4) (𝓝[>] (Hh x)) (𝓝 (Fv F 4 (Hh x))) :=
      ((Fv_cont F 4).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hT ?_
    filter_upwards [ev] with h hh
    exact (stmt6_w F hF hh.1.1 hh.2 hh.1.2).2.1
  rcases hle.lt_or_eq with hlt | heq
  · exact hlt
  exfalso
  have hZ3 : ⟪F.N 3, Zv x (Hh x)⟫ = 0 := hF3
  have hZ4 : ⟪F.N 4, Zv x (Hh x)⟫ = 0 := heq
  have hM3 : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  have hM4 : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 4 (by decide), F.zero 4 0 (by decide)]; ring
  have hM0 : ⟪x 4 - x 0, x 4 - x 0⟫ ≠ 0 := (real_inner_self_pos.2 (sub_ne_zero.2 (hinj.ne (by decide)))).ne'
  have hMne : x 4 - x 0 ≠ 0 := sub_ne_zero.2 (hinj.ne (by decide))
  obtain ⟨κ, hκ⟩ := perp_line (F.N 3) (F.N 4) (x 4 - x 0) (Zv x (Hh x)) (li_N3N4 F) hMne hM3 hM4 hZ3 hZ4
  have n0Z : ⟪F.N 0, Zv x (Hh x)⟫ < 0 := F0_neg F hO1 hI
  have n0M : ⟪F.N 0, x 4 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 0 0 (by decide)]; have := F.neg 0 4 (by decide); linarith
  have hκpos : 0 < κ := by
    rw [hκ, real_inner_smul_right] at n0Z
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (neg_nonneg.2 hc) (neg_nonneg.2 n0M.le)]
  obtain ⟨v0, v2, v6⟩ := dz_vals F (Hh x)
  have hZE : ⟪Zv x (Hh x), x 2 - x 0⟫ = 1 - Hh x := by
    rw [real_inner_comm, zdiff (Hh x) 2 0, v2, v0]
  have hH1 := Hh_lt_one_h F hF
  rw [hκ, real_inner_smul_left] at hZE
  nlinarith [mul_nonneg hκpos.le (neg_nonneg.2 hME)]

-- from A36b.q_eq
theorem q_eq_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) :
    Yf x 3 1 = s * Yf x 4 1 + t * Yf x 5 1 := by
  have e := congrArg (fun y => ⟪F.N 1, y⟫) (h38_hx3 hF)
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at e
  have f3 := f_expand F 1 3
  have f4 := f_expand F 1 4
  have f5 := f_expand F 1 5
  rw [F.zero 1 0 (by decide)] at e
  rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at f3 f4 f5
  have hneg := F.neg 1 2 (by decide)
  have : (Yf x 3 1 - (s * Yf x 4 1 + t * Yf x 5 1)) * F.f 1 (x 2) = 0 := by
    linear_combination (-1 : ℝ) * f3 + s * f4 + t * f5 + e
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact absurd h hneg.ne

-- from A36b.e_lt_one
theorem e_lt_one_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (ht : 1 ≤ t) (hq : Yf x 3 1 < 1) :
    Yf x 5 1 < 1 := by
  have hs := h38_hs hF
  obtain ⟨-, he, -⟩ := yf_pos' F 5 (by decide)
  obtain ⟨-, hb, -⟩ := yf_pos' F 4 (by decide)
  have := q_eq_w F hF
  nlinarith [mul_pos hs hb, mul_nonneg (sub_nonneg.2 ht) he.le]

-- from A36b.n8y_nonneg
theorem n8y_nonneg_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x)
    (hJ : 0 ≤ ⟪F.N 8, x 2 - x 0⟫) : 0 ≤ ⟪F.N 8, x 2 - x 5⟫ := by
  have hCR := h38_dom hF
  have hO1 : OB1 x := hCR.1
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hfpos := yf52_pos' F
  have hws : 0 < ⟪F.N 3, Wn x⟫ ∧ ⟪F.N 8, Wn x⟫ ≤ 0 := ⟨hF.ws3, hF.ws⟩
  have hWne : Wn x ≠ 0 := by
    intro h; have := hws.1; rw [h, inner_zero_right] at this; exact lt_irrefl _ this
  have hEne : x 2 - x 0 ≠ 0 := sub_ne_zero.2 (hinj.ne (by decide))
  have hN2ne := N_ne_zero F 2
  obtain ⟨d0, d2, -, -, -, -⟩ := depth_all F hO1
  have hEW : ⟪x 2 - x 0, Wn x⟫ = 0 := by
    rw [show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) by abel, inner_sub_left, d0, d2]; ring
  have hEN2 : ⟪x 2 - x 0, F.N 2⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub, F.zero 2 2 (by decide), F.zero 2 0 (by decide)]; ring
  have hWN2 : ⟪Wn x, F.N 2⟫ = 0 := by
    rw [real_inner_comm, inner_Wn F 2, n2_V025_zero F, mul_zero]
  have hEE : 0 < ⟪x 2 - x 0, x 2 - x 0⟫ := real_inner_self_pos.2 hEne
  have hWW : 0 < ⟪Wn x, Wn x⟫ := real_inner_self_pos.2 hWne
  have hnn : 0 < ⟪F.N 2, F.N 2⟫ := real_inner_self_pos.2 hN2ne
  have key := orth3_inner (x 2 - x 0) (Wn x) (F.N 2) (F.N 8) (x 2 - x 5) hEne hWne hN2ne hEW hEN2 hWN2
  have e1 : x 2 - x 5 = (x 2 - x 0) - (x 5 - x 0) := by abel
  have hyN2 : ⟪x 2 - x 5, F.N 2⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub, F.zero 2 2 (by decide), F.zero 2 5 (by decide)]; ring
  have hlt := b2_lt_EE F hO
  have hcm := real_inner_comm (x 2 - x 0) (x 5 - x 0)
  have hyE : 0 < ⟪x 2 - x 5, x 2 - x 0⟫ := by
    rw [e1, inner_sub_left]; linarith
  have hNW : ⟪x 5 - x 0, Wn x⟫ = Yf x 5 2 * ⟪Wn x, Wn x⟫ := NW_eq F hO1
  have hyW : ⟪x 2 - x 5, Wn x⟫ = -(Yf x 5 2 * ⟪Wn x, Wn x⟫) := by
    rw [e1, inner_sub_left, hEW, hNW]; ring
  have t1 : 0 ≤ ⟪F.N 8, x 2 - x 0⟫ * ⟪x 2 - x 5, x 2 - x 0⟫ / ⟪x 2 - x 0, x 2 - x 0⟫ :=
    div_nonneg (mul_nonneg hJ hyE.le) hEE.le
  have t2 : 0 ≤ ⟪F.N 8, Wn x⟫ * ⟪x 2 - x 5, Wn x⟫ / ⟪Wn x, Wn x⟫ := by
    apply div_nonneg _ hWW.le
    rw [hyW]
    nlinarith [hws.2, mul_pos hfpos hWW]
  rw [hyN2] at key
  simp only [mul_zero, zero_div, add_zero] at key
  rw [key]
  linarith

-- from A36b.z4_gt
theorem z4_gt_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x)
    (ht : 1 ≤ t) (hq : Yf x 3 1 < 1) (hJ : 0 ≤ ⟪F.N 8, x 2 - x 0⟫) :
    1 < ⟪x 4 - x 1, Zv x (Hh x)⟫ := by
  obtain ⟨hd, he0, hf⟩ := yf_pos' F 5 (by decide)
  obtain ⟨ha, hb, hc⟩ := yf_pos' F 4 (by decide)
  have he1 := e_lt_one_w F hF ht hq
  have hHe := Hh_eq hd
  have hy := n8y_nonneg_w F hF hO hJ
  rw [zdepth F (Hh x) 4]
  have hid : Yf x 5 0 • (x 4 - x 6) = -Yf x 4 0 • (x 2 - x 5) +
      (Yf x 4 1 * Yf x 5 0 + Yf x 4 0 * (1 - Yf x 5 1)) • (x 2 - x 6) +
      (Yf x 5 0 * (Yf x 4 0 * Hh x + Yf x 4 1 + Yf x 4 2 - 1)) • (x 6 - x 1) := by
    have e1 : x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) := by abel
    have e2 : x 2 - x 5 = (x 2 - x 1) - (x 5 - x 1) := by abel
    have e3 : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
    rw [e1, e2, e3, hxY F 4, hxY F 5]
    match_scalars <;>
    first
    | ring1
    | linear_combination (Yf x 4 0) * hHe
    | linear_combination (-(Yf x 4 0)) * hHe
  have hn := congrArg (fun v => ⟪F.N 8, v⟫) hid
  simp only [inner_smul_right, inner_add_right, neg_smul, inner_neg_right] at hn
  have h46 : ⟪F.N 8, x 4 - x 6⟫ = 0 := by
    rw [F.inner_sub, F.zero 8 4 (by decide), F.zero 8 6 (by decide)]; ring
  have hT := tie8 F
  have hC : 0 < ⟪F.N 8, x 6 - x 1⟫ := by
    rw [F.inner_sub, F.zero 8 6 (by decide)]; have := F.neg 8 1 (by decide); linarith
  rw [h46] at hn
  by_contra hcon
  push Not at hcon
  have hz : Yf x 4 0 * Hh x + Yf x 4 1 + Yf x 4 2 - 1 ≤ 0 := by linarith
  have hcoef : 0 < Yf x 4 1 * Yf x 5 0 + Yf x 4 0 * (1 - Yf x 5 1) := by
    have := mul_pos hb hd; have := mul_pos ha (sub_pos.2 he1); linarith
  nlinarith [mul_nonneg ha.le hy, mul_pos hcoef (neg_pos.2 hT),
    mul_nonneg (mul_nonneg hd.le (neg_nonneg.2 hz)) hC.le]

/-! ## 5. `Orth235` -/

-- from A36b.orth235_of
theorem orth235_of_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x) {u : ℝ}
    (hu : 0 < u) (hQ : F.N 3 = u • (x 5 - x 2)) : Orth235 x F := by
  have hCR := h38_dom hF
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have z35 : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
  have z34 : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  rw [hQ, real_inner_smul_left] at z35 z34
  have y5 : ⟪x 5 - x 2, x 5 - x 0⟫ = 0 := by
    rcases mul_eq_zero.1 z35 with h | h
    · exact absurd h hu.ne'
    · exact h
  have y4 : ⟪x 5 - x 2, x 4 - x 0⟫ = 0 := by
    rcases mul_eq_zero.1 z34 with h | h
    · exact absurd h hu.ne'
    · exact h
  have e25 : x 5 - x 2 = (x 5 - x 0) - (x 2 - x 0) := by abel
  have hb2 : ⟪x 2 - x 0, x 5 - x 0⟫ = ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [e25, inner_sub_left] at y5; linarith
  obtain ⟨h3r, -⟩ := A33Rows.rows hCR (h38_hr hF)
  have hO2 := hO.2
  have e35 : x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
  rw [e35, inner_sub_left] at hO2
  have hb3 : ⟪x 3 - x 0, x 5 - x 0⟫ = ⟪x 5 - x 0, x 5 - x 0⟫ := by linarith
  refine ⟨hb2, hb3, ?_, ?_, ⟨u, hu, hQ⟩⟩
  · have e : x 2 - x 5 = -(x 5 - x 2) := by abel
    rw [e, inner_neg_left, y4]; ring
  · have hy6 : ⟪x 2 - x 5, F.N 6⟫ = 0 := by
      rw [real_inner_comm, F.inner_sub, F.zero 6 2 (by decide), F.zero 6 5 (by decide)]; ring
    have hu6 : ⟪x 3 - x 5, F.N 6⟫ = 0 := by
      rw [real_inner_comm, F.inner_sub, F.zero 6 3 (by decide), F.zero 6 5 (by decide)]; ring
    have hyN : ⟪x 2 - x 5, x 5 - x 0⟫ = 0 := by
      have : ⟪x 2 - x 5, x 5 - x 0⟫ = -⟪x 5 - x 2, x 5 - x 0⟫ := by
        rw [← inner_neg_left]; congr 1; abel
      rw [this, y5]; ring
    have huN : ⟪x 3 - x 5, x 5 - x 0⟫ = 0 := by rw [e35, inner_sub_left]; linarith
    obtain ⟨κ, hκ⟩ := perp_line (x 2 - x 5) (x 3 - x 5) (F.N 6) (x 5 - x 0) (li_yu F) (N_ne_zero F 6)
      hy6 hu6 hyN huN
    refine ⟨κ, ?_, hκ⟩
    have hpos : 0 < ⟪F.N 6, x 5 - x 0⟫ := by
      rw [F.inner_sub, F.zero 6 5 (by decide)]; have := F.neg 6 0 (by decide); linarith
    have hn6 : 0 < ⟪F.N 6, F.N 6⟫ := real_inner_self_pos.2 (N_ne_zero F 6)
    rw [hκ, real_inner_smul_right] at hpos
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (neg_nonneg.2 hc) hn6.le]

-- from A36b.fac3_orth
theorem fac3_orth_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x)
    (h5 : R5 x < 1) (hq : Yf x 3 1 < 1) (ht : 1 ≤ t) (hF3 : Fv F 3 (Hh x) = 0)
    (hME : ⟪x 4 - x 0, x 2 - x 0⟫ ≤ 0) (hJ : 0 ≤ ⟪F.N 8, x 2 - x 0⟫) : Orth235 x F := by
  have hI := In1_Hh_h F hF h5
  obtain ⟨hd, -, -⟩ := yf_pos' F 5 (by decide)
  have hH := Hh_eq hd
  have hF2 := f2H_neg_h F hF hO
  have hF6 : 0 < Fv F 6 (Hh x) := by
    by_contra hc; push Not at hc
    exact hq.ne (subB_holds'_w F hF h5 hc).1
  have hF4 := f4_neg_w F hF hO h5 hF3 hME
  have hz4 := z4_gt_w F hF hO ht hq hJ
  obtain ⟨u, v, hu, hv, hQ⟩ := subC_Q_w F hF hI hH hF2 hF6 hF3
  have hv0 : v = 0 := by
    by_contra hne
    have hvp : 0 < v := lt_of_le_of_ne hv (Ne.symm hne)
    set ε : ℝ := v / (2 * (1 + u)) with hε
    have hεp : 0 < ε := by positivity
    have huε : u * ε < v := by
      rw [hε, ← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith
    obtain ⟨T, hT1, hT2⟩ := tilt_exists_dot _ _ (li_pair_5226 F) ε (-1)
    refine tilt2_false_w F hF hI hH hF2 hF6 hF3 hF4 hz4 T (by rw [hT1]; exact hεp) (by rw [hT2]; norm_num) ?_
    rw [hQ, inner_add_left, real_inner_smul_left, real_inner_smul_left, hT1, hT2]
    nlinarith
  subst hv0
  simp only [zero_smul, add_zero] at hQ
  have hupos : 0 < u := by
    rcases hu.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h, zero_smul] at hQ; exact N_ne_zero F 3 hQ
  exact orth235_of_w F hF hO hupos hQ

-- from A36b.jge_of_a_lt_one
theorem jge_of_a_lt_one_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t)
    (ha : Yf x 4 0 < 1) (hME : ⟪x 4 - x 0, x 2 - x 0⟫ ≤ 0) : 0 ≤ ⟪F.N 8, x 2 - x 0⟫ := by
  by_contra hJ
  push Not at hJ
  have hs : Wire60.Surv48 x F := surv48_h38 F hF
  have hO1 : OB1 x := (h38_dom hF).1
  have hinj := Minimality.H24.SAT.inj_of_fac F
  rcases hs with h | ⟨h1, -⟩
  · exact absurd h (not_le.2 hJ)
  obtain ⟨-, hb, hc⟩ := yf_pos' F 4 (by decide)
  have hjk : 0 ≤ gJ x - gK x := by
    have e : ⟪x 6 - x 1, x 2 - x 0⟫ = gJ x - gK x := by
      have e1 : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
      rw [e1, inner_sub_right]
      have c1 := real_inner_comm (x 2 - x 1) (x 6 - x 1)
      have c2 := real_inner_comm (x 0 - x 1) (x 6 - x 1)
      simp only [gJ, gK]; linarith
    rw [← e, inner_sub_left]; linarith
  have hM : x 4 - x 0 = (Yf x 4 0 - 1) • (x 0 - x 1) + Yf x 4 1 • (x 2 - x 1) + Yf x 4 2 • (x 6 - x 1) := by
    have := hxY F 4
    rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, this]; module
  have hE : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
  have hME' : ⟪x 4 - x 0, x 2 - x 0⟫ = -(Yf x 4 0 - 1) * (gG x + gI x) + Yf x 4 1 * (gX x + gI x) +
      Yf x 4 2 * (gJ x - gK x) := by
    rw [hM, hE, me_expand]
    simp only [gG, gI, gJ, gX, gK]
    ring
  have hg : 0 < gG x := real_inner_self_pos.2 (sub_ne_zero.2 (hinj.ne (by decide)))
  have hi := gI_nn hO1
  have hX := gX_pos F
  rw [hME'] at hME
  nlinarith [mul_pos (sub_pos.2 ha) (show 0 < gG x + gI x by linarith),
    mul_pos hb (show 0 < gX x + gI x by linarith), mul_nonneg hc.le hjk]

-- from A36b.redD_split
theorem redD_split_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x)
    (hD : RedD x F t) : RedA x ∨ RedD3 x F t := by
  by_cases h5 : R5 x < 1
  · right
    refine ⟨hD, h5, ?_⟩
    rcases (h38_hq hF).lt_or_eq with hq | hq
    · by_cases hJ : 0 ≤ ⟪F.N 8, x 2 - x 0⟫
      · exact Or.inr (Or.inl (fac3_orth_w F hF hO h5 hq hD.1 hD.2.1 hD.2.2 hJ))
      · have hs : Wire60.Surv48 x F := surv48_h38 F hF
        rcases hs with h | h
        · exact absurd h hJ
        · exact Or.inr (Or.inr ⟨not_le.1 hJ, h⟩)
    · exact Or.inl hq
  · exact Or.inl (not_lt.1 h5)

/-! ## `SubC` and the reduction (10) on `H38Facts` -/

theorem subC_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hOpen : Open38 x)
    (h5 : R5 x < 1) (hF2 : Fv F 2 (Hh x) < 0) (hF6 : 0 < Fv F 6 (Hh x)) (hF3 : Fv F 3 (Hh x) = 0) :
    1 ≤ t ∧ ⟪x 4 - x 0, x 2 - x 0⟫ ≤ 0 := by
  have hI := In1_Hh_h F hF h5
  obtain ⟨hd, -, -⟩ := yf_pos' F 5 (by decide)
  have hH := Hh_eq hd
  obtain ⟨u, v, hu, hv, hQ⟩ := subC_Q_w F hF hI hH hF2 hF6 hF3
  obtain ⟨hME, hMN⟩ := subC_ME_w F hF hv hQ
  refine ⟨?_, hME⟩
  have e : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
    rw [show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel, h38_hx3 hF]; module
  have hop := hOpen.2
  rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hop
  have hNN := inner_F5_pos F
  have hs := h38_hs hF
  by_contra hlt
  push Not at hlt
  nlinarith [mul_nonneg hs.le (neg_nonneg.2 hMN), mul_pos hNN (sub_pos.2 hlt)]

/-- A30 (10) on `H38Facts` without the `chi` disjunct (`SubA` is replaced by `f2H_neg_h`). -/
theorem open38_reduce_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x) :
    1 ≤ R5 x ∨
      (Yf x 3 1 = 1 ∧ Yf x 5 1 < 1 ∧ omega3 x < 1 ∧ gI x ≤ gK x ∧ Fv F 6 (Hh x) ≤ 0) ∨
      (1 ≤ t ∧ Fv F 3 (Hh x) = 0 ∧ ⟪x 4 - x 0, x 2 - x 0⟫ ≤ 0) := by
  by_cases h5 : 1 ≤ R5 x
  · exact Or.inl h5
  push Not at h5
  have hI := In1_Hh_h F hF h5
  have hF2 := f2H_neg_h F hF hO
  by_cases hF6 : Fv F 6 (Hh x) ≤ 0
  · obtain ⟨a, b, c, d⟩ := subB_holds'_w F hF h5 hF6
    exact Or.inr (Or.inl ⟨a, b, c, d, hF6⟩)
  push Not at hF6
  obtain ⟨hd, -, -⟩ := yf_pos' F 5 (by decide)
  have hHe := Hh_eq hd
  have hH1 := Hh_lt_one_h F hF
  have hge : 0 ≤ Fv F 3 (Hh x) := by
    by_contra hn
    push Not at hn
    have hS : IsOpen {h | In1 x h ∧ Fv F 2 h < 0 ∧ Fv F 3 h < 0} :=
      (In1_open x).inter (((isOpen_lt (Fv_cont F 2) continuous_const)).inter
        (isOpen_lt (Fv_cont F 3) continuous_const))
    have e0 : ∀ᶠ h in 𝓝 (Hh x), (In1 x h ∧ Fv F 2 h < 0 ∧ Fv F 3 h < 0) := hS.mem_nhds ⟨hI, hF2, hn⟩
    have ev : ∀ᶠ h in 𝓝[>] (Hh x), (In1 x h ∧ Fv F 2 h < 0 ∧ Fv F 3 h < 0) ∧ Hh x < h :=
      (eventually_nhdsWithin_of_eventually_nhds e0).and self_mem_nhdsWithin
    obtain ⟨h, ⟨h1, h2, h3⟩, h4⟩ := ev.exists
    exact absurd (stmt6_w F hF h1 h4 h2).1 (not_le.2 h3)
  have hle : Fv F 3 (Hh x) ≤ 0 := by
    by_contra hn
    push Not at hn
    have hS : IsOpen {h | In1 x h ∧ Fv F 2 h < 0 ∧ 0 < Fv F 6 h ∧ 0 < Fv F 3 h ∧
        h < Yf x 5 0 * h + Yf x 5 1 + Yf x 5 2} :=
      (In1_open x).inter (((isOpen_lt (Fv_cont F 2) continuous_const)).inter
        ((isOpen_lt continuous_const (Fv_cont F 6)).inter ((isOpen_lt continuous_const (Fv_cont F 3)).inter
          (isOpen_lt continuous_id (by fun_prop)))))
    have e0 : ∀ᶠ h in 𝓝 (Hh x), (In1 x h ∧ Fv F 2 h < 0 ∧ 0 < Fv F 6 h ∧ 0 < Fv F 3 h ∧
        h < Yf x 5 0 * h + Yf x 5 1 + Yf x 5 2) := hS.mem_nhds ⟨hI, hF2, hF6, hn, by linarith⟩
    have ev : ∀ᶠ h in 𝓝[<] (Hh x), (In1 x h ∧ Fv F 2 h < 0 ∧ 0 < Fv F 6 h ∧ 0 < Fv F 3 h ∧
        h < Yf x 5 0 * h + Yf x 5 1 + Yf x 5 2) ∧ h < Hh x :=
      (eventually_nhdsWithin_of_eventually_nhds e0).and self_mem_nhdsWithin
    obtain ⟨h, ⟨h1, h2, h3, h4, h5'⟩, h6⟩ := ev.exists
    exact absurd (stmt7_w F hF h1 h6 h2 h3 h5') (not_le.2 h4)
  have h3 : Fv F 3 (Hh x) = 0 := le_antisymm hle hge
  obtain ⟨c1, c2⟩ := subC_w F hF hO h5 hF2 hF6 h3
  exact Or.inr (Or.inr ⟨c1, h3, c2⟩)

theorem redC2_of_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hC : RedC x F)
    (h5 : R5 x < 1) : RedC2 x F :=
  ⟨hC, h5, fac6_dlt_h F hF h5 hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.2⟩

theorem open38_reduce_v2_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x) :
    RedA x ∨ RedC2 x F ∨ RedD x F t := by
  rcases open38_reduce_w F hF hO with h | h | h
  · exact Or.inl h
  · by_cases h5 : R5 x < 1
    · exact Or.inr (Or.inl (redC2_of_w F hF h h5))
    · exact Or.inl (not_lt.1 h5)
  · exact Or.inr (Or.inr h)

/-! ## the residue -/

/-- `Open38Res3` with `B17Facts` replaced by `H38Facts` (same disjunct structure). -/
def H38Res (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  H38Facts x F s t ∧ Open38 x ∧
  ⟪x 3 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ ∧ ⟪x 6 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ ∧
  (((1 < t ∨ (t = 1 ∧ ⟪x 4 - x 0, x 5 - x 0⟫ = 0 ∧ ⟪x 4 - x 0, x 2 - x 0⟫ = 0)) ∧
      (RedA x ∨ RedC2 x F ∨ RedD3 x F t)) ∨
   ((t ≤ 1 ∧ 0 < ⟪x 2 - x 5, x 3 - x 5⟫ ∧ oblX0 x 3 < oblX0 x 5 ∧ oblX2 x 5 < oblX2 x 3 ∧
        0 < ⟪x 2 - x 1, x 3 - x 5⟫) ∧ (RedA x ∨ RedD3 x F t)) ∨
   ((t ≤ 1 ∧ 0 < ⟪x 2 - x 5, x 3 - x 5⟫ ∧ oblX0 x 3 < oblX0 x 5 ∧ oblX2 x 3 = 1 ∧ oblX2 x 5 = 1 ∧
      (0 < ⟪x 2 - x 1, x 3 - x 5⟫ ∨ (⟪x 0 - x 1, x 2 - x 1⟫ = 0 ∧ ⟪x 2 - x 1, x 6 - x 1⟫ = 0))) ∧
    (RedA x ∨ RedD3 x F t)))

/-- **The residue on `H38Facts`** (ports `open38Res_of`, `open38Res'_of`, `open38Res2_of`, `open38Res3_of`). -/
theorem h38Res_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x) :
    H38Res x F s t := by
  have hCR := h38_dom hF
  have hnl := h38_hnl hF
  obtain ⟨h3, h6⟩ := A33Rows.rows hCR (h38_hr hF)
  refine ⟨hF, hO, h3, h6, ?_⟩
  have hred := open38_reduce_v2_w F hF hO
  have key : RedD x F t → RedA x ∨ RedD3 x F t := redD_split_w F hF hO
  have hredD : RedA x ∨ RedD3 x F t → RedA x ∨ RedD3 x F t := id
  have hA := open38_a33_h F hF hO
  rcases hA with h1 | h1 | ⟨ht, hy, hpd, hqe⟩ | ⟨ht, hy, hpd, hqe⟩ | ⟨ht, hy, hpd, hq1, he1⟩
  · refine Or.inl ⟨Or.inl h1, ?_⟩
    rcases hred with r | r | r
    · exact Or.inl r
    · exact Or.inr (Or.inl r)
    · rcases key r with r' | r'
      · exact Or.inl r'
      · exact Or.inr (Or.inr r')
  · refine Or.inl ⟨Or.inr h1, ?_⟩
    rcases hred with r | r | r
    · exact Or.inl r
    · exact Or.inr (Or.inl r)
    · rcases key r with r' | r'
      · exact Or.inl r'
      · exact Or.inr (Or.inr r')
  · exact absurd (caseC_close_h F hF hO hy hpd hqe) hnl
  · -- case D
    have hB : 0 < ⟪x 2 - x 1, x 3 - x 5⟫ := by
      by_contra hB
      push Not at hB
      exact hnl (caseDE_close_h F hF ht hO hy hpd hqe.le hB (fun _ => Or.inl hqe))
    refine Or.inr (Or.inl ⟨⟨ht, hy, hpd, hqe, hB⟩, ?_⟩)
    rcases hred with r | r | r
    · exact Or.inl r
    · exact absurd (redC2_pd_false F r hpd) id
    · exact key r
  · -- case E
    have hres : 0 < ⟪x 2 - x 1, x 3 - x 5⟫ ∨ (⟪x 0 - x 1, x 2 - x 1⟫ = 0 ∧ ⟪x 2 - x 1, x 6 - x 1⟫ = 0) := by
      by_contra hres
      push Not at hres
      exact hnl (caseDE_close_h F hF ht hO hy hpd (by linarith) hres.1
        (fun _ => Or.inr (fun hh => by
          have := hres.2 hh.1; exact absurd hh.2 this)))
    refine Or.inr (Or.inr ⟨⟨ht, hy, hpd, hq1, he1, hres⟩, ?_⟩)
    rcases hred with r | r | r
    · exact Or.inl r
    · exact absurd (redC2_pd_false F r hpd) id
    · exact key r

/-- the B17 residue implies the H38 residue (strict half: one leaf `H38Res → False`). -/
theorem h38Res_of_res3 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : A36b.Open38Res3 x F s t) : H38Res x F s t := by
  obtain ⟨hF, hO, h3, h6, hc⟩ := h
  exact ⟨h38_of_b17 hF, hO, h3, h6, hc⟩

/-- `ResOpen38` from the single leaf `H38Res → False` (strict half via `h38_of_b17`). -/
theorem resOpen38_of_h38Res (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : H38Res x F s t → False) :
    ResOpen38 x F s t :=
  fun hF hO => h (h38Res_of F (h38_of_b17 hF) hO)

/-- crown provider without the `a <= 1` / `b2 > 0` split (`A38b.b2_pos_gen`). -/
theorem h38_of_crown_gen {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2) (hk3 : 0 < ⟪F.N 3, bE9 x⟫) :
    H38Facts x F s t :=
  h38_of_crown_b2 hCR hRN hr (Minimality.A38b.b2_pos_gen hCR hRN hr hk3)

end Minimality.H38b
