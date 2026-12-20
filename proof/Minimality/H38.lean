module

public import Minimality.A36
public import Minimality.A37
public import Minimality.Crown38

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
open Minimality.NSCrown Minimality.NSCrown2

namespace Minimality.H38

variable {x : Fin 7 → ℝ³}

/-- **H38** (Astra A39): the crown facts of `Crown38.CrownFacts` plus the WEAK box row `D >= 0`,
`w (X + i) <= g + i` (`X = Gm 1 1`, `i = -Gm 0 1`, `g = Gm 0 0`; `RN7` is the equality case). -/
structure H38Facts (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop extends CrownFacts x F s t where
  hD : omega3 x * (Gm x 1 1 - Gm x 0 1) ≤ Gm x 0 0 - Gm x 0 1

theorem h38_dom {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : H38Facts x F s t) : CoreRestDomain x F s t := h.dom
theorem h38_hx3 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : H38Facts x F s t) :
    x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := cf_hx3 h.toCrownFacts
theorem h38_hs {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : H38Facts x F s t) : 0 < s := cf_hs h.toCrownFacts
theorem h38_ht {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : H38Facts x F s t) : 0 < t := cf_ht h.toCrownFacts
theorem h38_hnl {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : H38Facts x F s t) : ¬ Gen.LexAny F := cf_hnl h.toCrownFacts
theorem h38_hb2 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : H38Facts x F s t) :
    0 < ⟪x 2 - x 0, x 5 - x 0⟫ := cf_hb2 h.toCrownFacts
theorem h38_hq {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : H38Facts x F s t) : Yf x 3 1 ≤ 1 := h.hq
theorem h38_hr {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : H38Facts x F s t) : 1 < Yf x 3 2 := h.hr
theorem h38_h7 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : H38Facts x F s t) : 0 < ⟪F.N 7, x 5 - x 0⟫ := h.h7

theorem gI_sq_lt (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) : gI x ^ 2 < gG x * gX x := by
  have hcs := cs_strict F hO
  simp only [gI, gG, gX]; nlinarith

/-! ## `T . W > 0` from `M . W <= 0` (Astra A39 section 1) -/

theorem tw_pure {a b c m h v W2 : ℝ} (hc : 0 < c) (hW2 : 0 < W2) (hWW : W2 = m * h + v)
    (hm : a + b - 1 < c * m) (hs : 0 < a + b + c - 1) (hM : (a + b - 1) * h + c * v ≤ 0) : 0 < h - v := by
  have h1 : 0 < h := by
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg (sub_nonneg.2 hm.le) (neg_nonneg.2 hn), mul_pos hc hW2]
  have : 0 < c * (h - v) := by nlinarith [mul_pos hs h1]
  exact pos_of_mul_pos_right this hc.le

theorem tw_pos_h38 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hws3 : 0 < ⟪F.N 3, Wn x⟫) (hmW : ⟪x 4 - x 0, Wn x⟫ ≤ 0) : 0 < ⟪x 2 - x 6, Wn x⟫ := by
  have hO1 : OB1 x := hCR.1
  obtain ⟨hA, hB, -, -⟩ := v012_pos_of_ob1 F hO1
  have hAB : A025 x + B025 x ≠ 0 := by unfold A025 B025; linarith
  obtain ⟨d0, d2, d6, -, -, -⟩ := depth_all F hO1
  have hWne : Wn x ≠ 0 := by
    intro h; have := hws3; rw [h, inner_zero_right] at this; exact lt_irrefl _ this
  have hW2 : 0 < ⟪Wn x, Wn x⟫ := real_inner_self_pos.2 hWne
  have hWW : ⟪Wn x, Wn x⟫ = o5_of x * P17 x + S17 x := by
    have e := Wn_expand F hAB
    nth_rewrite 2 [e]
    simp only [inner_add_right, real_inner_smul_right]
    rw [real_inner_comm (x 0 - x 1), real_inner_comm (x 2 - x 1), real_inner_comm (x 6 - x 1), d0, d2, d6]
    field_simp
    ring
  have hM : ⟪x 4 - x 0, Wn x⟫ = (Yf x 4 0 + Yf x 4 1 - 1) * P17 x + Yf x 4 2 * S17 x := by
    have hN : x 4 - x 0 = (Yf x 4 0 - 1) • (x 0 - x 1) + Yf x 4 1 • (x 2 - x 1) + Yf x 4 2 • (x 6 - x 1) := by
      have := hxY F 4
      rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, this]; module
    rw [hN]
    simp only [inner_add_left, real_inner_smul_left]
    rw [d0, d2, d6]; ring
  have hcm := Minimality.B17W0.cm_gt F
  have hy := yf_obl F 4
  rw [← hy.1, ← hy.2.1, ← hy.2.2, ← o5_eq_omega5 F] at hcm
  have hs4 := sum4_pos F hCR
  have hc4 : 0 < Yf x 4 2 := (yf_pos' F 4 (by decide)).2.2
  have := tw_pure (a := Yf x 4 0) (b := Yf x 4 1) (c := Yf x 4 2) (m := o5_of x) (h := P17 x) (v := S17 x)
    hc4 hW2 (by rw [hWW]) hcm (by linarith) (by rw [← hM]; exact hmW)
  rw [inner_sub_left]
  have e2 := d2
  have e6 := d6
  rw [inner_sub_left] at e2 e6
  nlinarith

/-! ## the weak-`D` form of `A36.fac6_pure` (Astra 2c) -/

set_option maxHeartbeats 1000000 in
theorem fac6_pure_h {g i j k X Y p r d e f w α β γ Lc Bc Kc : ℝ}
    (hY : 0 < Y) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hGAC : j ^ 2 < g * Y) (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p) (hwp : w * p = r)
    (hr : 1 < r) (hf : 0 < f) (he1 : e < 1)
    (hbox : w * (X + i) ≤ g + i) (hX : 0 < X) (hGX : i ^ 2 < g * X) (hcrown : 0 ≤ p * (g - w * i) - r * (j + w * k))
    (hmir : g + j ≤ w * (Y + j))
    (hNP : (d - 1) * (g - w * j) - e * (i + w * k) + f * (w * Y - j) = 0)
    (hα : 0 < α) (hβ : 0 < β) (hrow : (Y + k) * γ = (X + k) * β + (j - i) * α)
    (hBc : 0 < Bc) (E3 : Lc * p + Bc * 1 + Kc * r = Bc) (E5 : Lc * d + Bc * e + Kc * f = Bc)
    (hF6 : Lc * α + Bc * β + Kc * γ ≤ 0) (hrd : 0 < r * d - p * f) : d < p := by
  subst hwp
  have ha0 : 0 ≤ (g - w * j) - w * (i + w * k) := by
    have : 0 ≤ p * ((g - w * j) - w * (i + w * k)) := by linarith only [hcrown]
    exact nonneg_of_mul_nonneg_right this hp
  have hb0 : 0 ≤ i + w * k := by positivity
  have hc_a : g - w * j ≤ w * Y - j := by linarith only [hmir]
  have hgwi : w * i ≤ g := by
    linarith only [ha0, mul_nonneg hw0.le hj, mul_nonneg (mul_nonneg hw0.le hw0.le) hk]
  have hc0 : 0 < w * Y - j := by
    by_contra hc
    push Not at hc
    have h1 : g ≤ w * j := by linarith only [hc, hc_a]
    have h2 : g * Y ≤ w * j * Y := mul_le_mul_of_nonneg_right h1 hY.le
    have h3 : w * j * Y = j * (w * Y) := by ring
    have h4 : j * (w * Y) ≤ j * j := mul_le_mul_of_nonneg_left (by linarith only [hc]) hj
    linarith only [hGAC, h2, h3, h4, sq j]
  have hg2 : w ^ 2 * X < g := by
    have k1 : (g - w * i) * (X + i) = g * X - i ^ 2 + i * (g + i - w * (X + i)) := by ring
    have hpos : 0 < (g - w * i) * (X + i) := by
      rw [k1]
      exact add_pos_of_pos_of_nonneg (sub_pos.2 hGX) (mul_nonneg hi (sub_nonneg.2 hbox))
    have hgi' : 0 < g - w * i := pos_of_mul_pos_left hpos (add_nonneg hX.le hi)
    have k2 : g - w ^ 2 * X = w * (g + i - w * (X + i)) + (1 - w) * (g - w * i) := by ring
    apply sub_pos.1
    rw [k2]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hw0.le (sub_nonneg.2 hbox))
      (mul_pos (sub_pos.2 hw1) hgi')
  have hYX : w * X < Y := by
    have : w * (w * X) < w * Y := by
      linarith only [hg2, hmir, mul_nonneg (sub_nonneg.2 hw1.le) hj]
    exact lt_of_mul_lt_mul_left this hw0.le
  -- (8')
  have h8 : w * (Y + k) * (γ - w * α) < (Y + k) * β := by
    have e1 : w * (Y + k) * (γ - w * α) = w * (X + k) * β + w * (j - i - w * (Y + k)) * α := by
      linear_combination w * hrow
    have c1 : 0 < (Y + k) - w * (X + k) := by
      linarith only [hYX, mul_nonneg (sub_nonneg.2 hw1.le) hk]
    have c2 : j - i - w * (Y + k) < 0 := by linarith only [hc0, hi, mul_nonneg hw0.le hk]
    linarith only [e1, mul_pos c1 hβ, mul_neg_of_pos_of_neg (mul_pos hw0 hα) c2]
  -- facet 6
  have hL : Lc = -(w * Kc) := by
    have : p * (Lc + w * Kc) = 0 := by linear_combination E3
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hp.ne'
    · linarith
  have hwdf : 0 < w * d - f := by
    have : 0 < p * (w * d - f) := by linarith only [hrd]
    exact pos_of_mul_pos_right this hp.le
  have hK : Kc * (f - w * d) = Bc * (1 - e) := by
    subst hL; linear_combination E5
  set κ := -Kc with hκ
  have hκ1 : κ * (w * d - f) = Bc * (1 - e) := by rw [hκ]; linarith only [hK]
  have hκpos : 0 < κ := by
    have : 0 < κ * (w * d - f) := by rw [hκ1]; exact mul_pos hBc (by linarith)
    exact pos_of_mul_pos_left this hwdf.le
  have hF6' : Bc * β ≤ κ * (γ - w * α) := by
    subst hL; rw [hκ]; linarith only [hF6]
  have hγw : 0 < γ - w * α := by
    exact pos_of_mul_pos_right ((mul_pos hBc hβ).trans_le hF6') hκpos.le
  have hκw : w * Bc < κ := by
    have hYk : 0 < Y + k := by linarith
    have : (Y + k) * (γ - w * α) * (w * Bc) < (Y + k) * (γ - w * α) * κ := by
      linarith only [mul_le_mul_of_nonneg_left hF6' hYk.le, mul_lt_mul_of_pos_left h8 hBc]
    exact lt_of_mul_lt_mul_left this (mul_pos hYk hγw).le
  -- the case d ≥ p
  by_contra hdp
  push Not at hdp
  have hp1 : 1 < p := by linarith only [hr, mul_pos hp (sub_pos.2 hw1)]
  have hwd : 1 < w * d := hr.trans_le (mul_le_mul_of_nonneg_left hdp hw0.le)
  have hd1 : 0 ≤ d - 1 := sub_nonneg.2 (hp1.le.trans hdp)
  have ha0' : 0 ≤ g - w * j := by linarith only [ha0, mul_nonneg hw0.le hb0]
  have hcrit : e * (i + w * k) = (d - 1) * (g - w * j) + f * (w * Y - j) := by linarith only [hNP]
  have hbpos : 0 < i + w * k := by
    by_contra hc; push Not at hc
    have h0 : i + w * k = 0 := le_antisymm hc hb0
    rw [h0, mul_zero] at hcrit
    linarith only [hcrit, mul_nonneg hd1 ha0', mul_pos hf hc0]
  have hbd : w * (d - 1 + f) ≤ e := by
    have h1 : (d - 1) * (w * (i + w * k)) ≤ (d - 1) * (g - w * j) :=
      mul_le_mul_of_nonneg_left (sub_nonneg.1 ha0) hd1
    have h2 : f * (w * (i + w * k)) ≤ f * (w * Y - j) :=
      mul_le_mul_of_nonneg_left ((sub_nonneg.1 ha0).trans hc_a) hf.le
    have h3 : w * (d - 1 + f) * (i + w * k) ≤ e * (i + w * k) := by
      linarith only [h1, h2, hcrit]
    exact le_of_mul_le_mul_right h3 hbpos
  have h1e : 1 - e < w * (1 - f) := by linarith only [hbd, hwd]
  have hf1 : 0 < 1 - f := pos_of_mul_pos_right ((sub_pos.2 he1).trans h1e) hw0.le
  have hA : κ * (1 - f) < κ * (w * d - f) := mul_lt_mul_of_pos_left (sub_lt_sub_right hwd f) hκpos
  have hB : Bc * (1 - e) < Bc * (w * (1 - f)) := mul_lt_mul_of_pos_left h1e hBc
  have hlt : κ * (1 - f) < w * Bc * (1 - f) := by linarith only [hA, hκ1, hB]
  exact (not_lt_of_ge (lt_of_mul_lt_mul_right hlt hf1.le).le) hκw

/-! ## copies from A33Sec3 -/

section
variable (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
include F

theorem u_decomp_h {s t : ℝ} (hF : H38Facts x F s t) :
    x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
  rw [show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel, h38_hx3 hF]; module

end

section
variable (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
include F

theorem n4u_nonneg_h {s t : ℝ} (hF : H38Facts x F s t) (ht : t ≤ 1) : 0 ≤ ⟪F.N 4, x 3 - x 5⟫ := by
  rw [u_decomp_h F hF, inner_add_right, real_inner_smul_right, real_inner_smul_right, nv' F 4 4 0,
    nv' F 4 5 0, F.zero 4 4 (by decide), F.zero 4 0 (by decide)]
  nlinarith [F.neg 4 5 (by decide)]

end

section
variable (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
include F

theorem yu_main_h {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x) (ht : t ≤ 1) :
    0 ≤ ⟪x 2 - x 5, x 3 - x 5⟫ ∧ (⟪x 2 - x 5, x 3 - x 5⟫ = 0 →
      t = 1 ∧ ⟪x 4 - x 0, x 5 - x 0⟫ = 0 ∧ ⟪x 4 - x 0, x 2 - x 0⟫ = 0) := by
  have hCR := h38_dom hF
  have hO1 : OB1 x := hCR.1
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hWne : Wn x ≠ 0 := by
    intro h; have := hF.ws3; rw [h, inner_zero_right] at this; exact lt_irrefl _ this
  have hEne : x 2 - x 0 ≠ 0 := sub_ne_zero.2 (hinj.ne (by decide))
  have hN2ne := N_ne_zero F 2
  obtain ⟨d0, d2, -, -, -, -⟩ := depth_all F hO1
  have hEW : ⟪x 2 - x 0, Wn x⟫ = 0 := by
    rw [show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) by abel, inner_sub_left, d0, d2]; ring
  have hEN2 : ⟪x 2 - x 0, F.N 2⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub, F.zero 2 2 (by decide), F.zero 2 0 (by decide)]; ring
  have hWN2 : ⟪Wn x, F.N 2⟫ = 0 := by
    rw [real_inner_comm, inner_Wn F 2, n2_V025_zero F, mul_zero]
  have hNN2 : ⟪x 5 - x 0, F.N 2⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub, F.zero 2 5 (by decide), F.zero 2 0 (by decide)]; ring
  have hyN2 : ⟪x 2 - x 5, F.N 2⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub, F.zero 2 2 (by decide), F.zero 2 5 (by decide)]; ring
  have hMW : ⟪x 4 - x 0, Wn x⟫ ≤ 0 := by
    exact hF.mW
  have hEE : 0 < ⟪x 2 - x 0, x 2 - x 0⟫ := real_inner_self_pos.2 hEne
  have hWW : 0 < ⟪Wn x, Wn x⟫ := real_inner_self_pos.2 hWne
  have hNW := O38SubC.NW_eq F hO1
  have hf := yf52_pos' F
  have hb : 0 < ⟪x 5 - x 0, x 2 - x 0⟫ := by rw [real_inner_comm]; exact h38_hb2 hF
  have hb' : ⟪x 5 - x 0, x 2 - x 0⟫ < ⟪x 2 - x 0, x 2 - x 0⟫ := by
    rw [real_inner_comm]; exact b2_lt_EE F hO
  have hs := h38_hs hF
  have hNWpos : 0 < ⟪x 5 - x 0, Wn x⟫ := by rw [hNW]; exact mul_pos hf hWW
  have k1 := O38SubC.orth3_inner (x 2 - x 0) (Wn x) (F.N 2) (x 3 - x 5) (x 5 - x 0) hEne hWne hN2ne
    hEW hEN2 hWN2
  have k2 := O38SubC.orth3_inner (x 2 - x 0) (Wn x) (F.N 2) (x 3 - x 5) (x 2 - x 5) hEne hWne hN2ne
    hEW hEN2 hWN2
  have hyE : ⟪x 2 - x 5, x 2 - x 0⟫ = ⟪x 2 - x 0, x 2 - x 0⟫ - ⟪x 5 - x 0, x 2 - x 0⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have hyW : ⟪x 2 - x 5, Wn x⟫ = -⟪x 5 - x 0, Wn x⟫ := by
    rw [show x 2 - x 5 = (x 2 - x 0) - (x 5 - x 0) by abel, inner_sub_left, hEW]; ring
  rw [hNN2] at k1
  rw [hyE, hyW, hyN2] at k2
  have hu := u_decomp_h F hF
  have hUW : ⟪x 3 - x 5, Wn x⟫ = s * ⟪x 4 - x 0, Wn x⟫ + (t - 1) * ⟪x 5 - x 0, Wn x⟫ := by
    rw [hu, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hW0 : ⟪x 3 - x 5, Wn x⟫ ≤ 0 := by
    rw [hUW]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hs.le hMW,
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) hNWpos.le]
  have hN0 : 0 ≤ ⟪x 3 - x 5, x 5 - x 0⟫ := hO.2
  obtain ⟨hy0, hyeq⟩ := yu_real (Ee := ⟪x 2 - x 0, x 2 - x 0⟫) (b := ⟪x 5 - x 0, x 2 - x 0⟫) (f := Yf x 5 2)
    (W2 := ⟪Wn x, Wn x⟫) (uE := ⟪x 3 - x 5, x 2 - x 0⟫) (uW := ⟪x 3 - x 5, Wn x⟫)
    (uN := ⟪x 3 - x 5, x 5 - x 0⟫) (uy := ⟪x 3 - x 5, x 2 - x 5⟫) (NW := ⟪x 5 - x 0, Wn x⟫)
    hEE hb hb' hf hWW hNW hN0 hW0 (by rw [k1]; ring) (by rw [k2]; ring)
  rw [real_inner_comm (x 2 - x 5) (x 3 - x 5)] at hy0 hyeq
  refine ⟨hy0, fun hz => ?_⟩
  obtain ⟨hE0, hW0', -⟩ := hyeq hz
  have ht1 : t = 1 := by
    have h0 : (t - 1) * ⟪x 5 - x 0, Wn x⟫ = 0 := by
      rw [hUW] at hW0'
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hs.le hMW,
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) hNWpos.le]
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · exact absurd h hNWpos.ne'
  subst ht1
  have hME : ⟪x 4 - x 0, x 2 - x 0⟫ = 0 := by
    have : s * ⟪x 4 - x 0, x 2 - x 0⟫ = 0 := by
      rw [hu, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hE0
      simpa using hE0
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hs.ne'
    · exact h
  have hMN : ⟪x 4 - x 0, x 5 - x 0⟫ = 0 := by
    have hN00 : ⟪x 3 - x 5, x 5 - x 0⟫ = 0 := by
      have := (yu_real (Ee := ⟪x 2 - x 0, x 2 - x 0⟫) (b := ⟪x 5 - x 0, x 2 - x 0⟫) (f := Yf x 5 2)
        (W2 := ⟪Wn x, Wn x⟫) (uE := ⟪x 3 - x 5, x 2 - x 0⟫) (uW := ⟪x 3 - x 5, Wn x⟫)
        (uN := ⟪x 3 - x 5, x 5 - x 0⟫) (uy := ⟪x 3 - x 5, x 2 - x 5⟫) (NW := ⟪x 5 - x 0, Wn x⟫)
        hEE hb hb' hf hWW hNW hN0 hW0 (by rw [k1]; ring) (by rw [k2]; ring)).2
      rw [real_inner_comm (x 2 - x 5) (x 3 - x 5)] at this
      exact (this hz).2.2
    have : s * ⟪x 4 - x 0, x 5 - x 0⟫ = 0 := by
      rw [hu, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hN00
      simpa using hN00
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hs.ne'
    · exact h
  exact ⟨rfl, hMN, hME⟩

end

section
variable (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
include F

theorem open38_a33_h {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x) : A33Res x t := by
  by_cases ht1 : 1 < t
  · exact Or.inl ht1
  push Not at ht1
  obtain ⟨hy0, heq⟩ := yu_main_h F hF hO ht1
  rcases hy0.lt_or_eq with hpos | hzero
  swap
  · exact Or.inr (Or.inl (heq hzero.symm))
  right; right
  have hCR := h38_dom hF
  have hO1 : OB1 x := hCR.1
  have hnl := h38_hnl hF
  have hfr := fr_le F hCR.2.1.1.2.1
  obtain ⟨hq1, hq0, -, -⟩ := A33Rows.crown_pack hCR (h38_hr hF)
  have hq1' : Yf x 3 1 ≤ 1 := h38_hq hF
  have hp : 0 < oblX0 x 3 := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hw := w_pos hCR
  have hwp : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1 := by
    have := w_mul_p F; rwa [(yf_obl F 3).1, (yf_obl F 3).2.1, (yf_obl F 3).2.2] at this
  have h4 := n4u_nonneg_h F hF ht1
  have hN0 : 0 ≤ ⟪x 5 - x 0, x 3 - x 5⟫ := by rw [real_inner_comm]; exact hO.2
  have hPN : 0 ≤ ⟪x 5 - x 0, Pv x⟫ := (mirror_rows hCR hq1').2
  by_cases hpd : oblX0 x 5 ≤ oblX0 x 3
  · by_cases hqe : oblX2 x 5 ≤ oblX2 x 3
    · exact absurd (closerA F hw hwp hp hq0 hq1 hfr hqe hpd h4 hN0 hpos hPN) hnl
    · push Not at hqe
      exact Or.inl ⟨ht1, hpos, hpd, hqe⟩
  · push Not at hpd
    rcases lt_trichotomy (oblX2 x 3) (oblX2 x 5) with hlt | heq' | hgt
    · exact absurd (closerB F hfr hpd (Or.inl hlt)
        (caseB_Au F hO1 hfr hpd hlt.le hpos hN0) hpos) hnl
    · by_cases hq1'' : oblX2 x 3 < 1
      · exact absurd (closerB F hfr hpd (Or.inr ⟨heq', hq1''⟩)
          (caseB_Au F hO1 hfr hpd heq'.le hpos hN0) hpos) hnl
      · have h1 : oblX2 x 3 = 1 := le_antisymm hq1 (not_lt.1 hq1'')
        exact Or.inr (Or.inr ⟨ht1, hpos, hpd, h1, by rw [← heq', h1]⟩)
    · exact Or.inr (Or.inl ⟨ht1, hpos, hpd, hgt⟩)

end

/-! ## copies from A33CDE -/

section
variable (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
include F

theorem caseC_close_h (hF : H38Facts x F s t) (hO : Open38 x) (hy : 0 < ⟪x 2 - x 5, x 3 - x 5⟫)
    (hpd : oblX0 x 5 ≤ oblX0 x 3) (hqe : oblX2 x 3 < oblX2 x 5) : Gen.LexAny F := by
  have hCR := h38_dom hF
  have hO1 : OB1 x := hCR.1
  have hfr := fr_le F hCR.2.1.1.2.1
  obtain ⟨hq1, hq0, -, -⟩ := Minimality.A33Rows.crown_pack hCR (h38_hr hF)
  have hq1' : Yf x 3 1 ≤ 1 := h38_hq hF
  have hp : 0 < oblX0 x 3 := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hwp : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1 := by
    have := w_mul_p F; rwa [(yf_obl F 3).1, (yf_obl F 3).2.1, (yf_obl F 3).2.2] at this
  have hN0 : 0 ≤ ⟪x 5 - x 0, x 3 - x 5⟫ := by rw [real_inner_comm]; exact hO.2
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hX : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.mpr (hx.ne (by decide)))
  have hY : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.mpr (hx.ne (by decide)))
  have hkey := keyC_alg hp hY hO1.2.1 hq1 hwp (mirror_rows hCR hq1').1
    (real_inner_mul_inner_self_le (x 0 - x 1) (x 6 - x 1))
  have hrd := rd_pf_pos F
  have hCu : 0 < ⟪x 6 - x 1, x 3 - x 5⟫ := by
    rw [uC_eq F]
    exact caseC_Cu_alg hp hY hO1.2.2 hpd hqe.le hrd hkey
  have hBu : ⟪x 2 - x 1, x 3 - x 5⟫ < 0 := by
    rw [uB_eq F]
    exact caseC_Bu_alg hO1.1 hO1.2.2 hX hpd hqe hfr
  exact closerC38 F hfr hpd hqe hy hN0 hBu hCu

end

section
variable (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
include F

theorem caseDE_close_h (hF : H38Facts x F s t) (ht : t ≤ 1) (hO : Open38 x)
    (hy : 0 < ⟪x 2 - x 5, x 3 - x 5⟫)
    (hpd : oblX0 x 3 < oblX0 x 5) (hqe : oblX2 x 5 ≤ oblX2 x 3)
    (hBu : ⟪x 2 - x 1, x 3 - x 5⟫ ≤ 0)
    (hBl : ⟪x 2 - x 1, x 3 - x 5⟫ = 0 → oblX2 x 5 < oblX2 x 3 ∨
      ¬ (⟪x 0 - x 1, x 2 - x 1⟫ = 0 ∧ ⟪x 2 - x 1, x 6 - x 1⟫ = 0)) : Gen.LexAny F := by
  have hCR := h38_dom hF
  have hO1 : OB1 x := hCR.1
  have hfr := fr_le F hCR.2.1.1.2.1
  obtain ⟨hq1, hq0, -, hH⟩ := Minimality.A33Rows.crown_pack hCR (h38_hr hF)
  have hq1' : Yf x 3 1 ≤ 1 := h38_hq hF
  have hp : 0 < oblX0 x 3 := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hw := w_pos hCR
  have hwp : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1 := by
    have := w_mul_p F; rwa [(yf_obl F 3).1, (yf_obl F 3).2.1, (yf_obl F 3).2.2] at this
  have hN0 : 0 ≤ ⟪x 5 - x 0, x 3 - x 5⟫ := by rw [real_inner_comm]; exact hO.2
  have h4 := n4u_nonneg_h F hF ht
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hX : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.mpr (hx.ne (by decide)))
  have hY : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.mpr (hx.ne (by decide)))
  have hr1 : 1 < oblX6 x 3 := by
    have := h38_hr hF; rwa [(yf_obl F 3).2.2] at this
  have hwk := wk_alg (p := oblX0 x 3) hw (by linarith) hq1 hwp hO1.1 hO1.2.1 (hH_gram F hH) (hN_gram _)
    (mirror_rows hCR hq1').1
  have hl : 1 < omega3 x * omega4 x :=
    Minimality.ChainTails3.omega34_gt_one (Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR)
  have h4' : 0 ≤ (oblX6 x 3 - oblX6 x 5) + omega4 x * (oblX2 x 5 - oblX2 x 3) -
      (oblX0 x 5 - oblX0 x 3) := by
    rw [Edge35.n4_expr F] at h4
    have := F.neg 4 1 (by decide)
    by_contra hc; push Not at hc
    nlinarith [mul_pos (neg_pos.2 this) (neg_pos.2 hc)]
  have hCu : 0 < ⟪x 6 - x 1, x 3 - x 5⟫ := by
    rw [uC_eq F]
    exact caseD_Cu_alg hY hw hO1.2.1 hpd hqe hl hwk h4'
  have hBl' : ⟪x 2 - x 1, x 3 - x 5⟫ = 0 → ⟪x 2 - x 1, Pv x⟫ < 0 := by
    intro h0
    have hP : ⟪x 2 - x 1, Pv x⟫ = ⟪x 0 - x 1, x 2 - x 1⟫ + omega3 x * ⟪x 2 - x 1, x 6 - x 1⟫ := by
      unfold Pv; rw [inner_add_right, real_inner_smul_right, real_inner_comm (x 0 - x 1) (x 2 - x 1)]
    rw [hP]
    rw [uB_eq F] at h0
    exact Bu_lex_alg hw hO1.1 hO1.2.2 hX (by
      rcases hBl (by rw [uB_eq F]; exact h0) with h | h
      · exact Or.inl h
      · exact Or.inr h) h0
  exact closerDE F hw hwp hp hq0 hq1 hfr hqe hpd h4 hy hN0 hBu hBl' hCu

end

/-! ## copies from O38Pencil -/

theorem hcrown_of_h (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) :
    0 ≤ Yf x 3 0 * (gG x - omega3 x * gI x) + (Yf x 3 1 - 1) * (omega3 x * gX x - gI x) -
      Yf x 3 2 * (gJ x + omega3 x * gK x) := by
  have hCR := h38_dom hF
  have hr := h38_hr hF
  have cd := (Minimality.A11.crown_data_of_rgt1 hCR hr).2.2.2.1
  have h2 := cd.2.1
  have e : x 3 - x 2 = Yf x 3 0 • (x 0 - x 1) + (Yf x 3 1 - 1) • (x 2 - x 1) + Yf x 3 2 • (x 6 - x 1) := by
    have := hxY F 3
    have e2 : x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) := by abel
    rw [e2, this]; module
  have hb : Minimality.C2E9.bE9 x = (1:ℝ) • (x 0 - x 1) + omega3 x • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) := by
    simp only [Minimality.C2E9.bE9, capView]
  have : 0 ≤ ⟪x 3 - x 2, Minimality.C2E9.bE9 x⟫ := by
    rw [inner_sub_left]; linarith
  rw [e, hb, inner_comb] at this
  linarith

theorem Hh_lt_one_h (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) : Hh x < 1 := by
  have hCR := h38_dom hF
  obtain ⟨hd, he, hf⟩ := yf_pos' F 5 (by decide)
  have T := Minimality.T24.M4.type24OfFac F
  obtain ⟨y0, y1, y2⟩ := yf_obl F 5
  have e5 := Minimality.T24.M4.eq5 F
  have h5 : 0 < omega5 x := (Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR).2.2.1
  rw [← y0, ← y1, ← y2] at e5
  have : 0 < omega5 x * Yf x 5 2 := mul_pos h5 hf
  unfold Hh
  rw [div_lt_one hd]
  linarith

theorem In1_Hh_h (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (h5 : R5 x < 1) : In1 x (Hh x) :=
  ⟨(R5_iff F).1 h5, neg_w_lt_Hh F, Hh_lt_one_h F hF⟩

section
variable (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
include F

theorem mirror_cut_h {s t : ℝ} (hF : H38Facts x F s t) (hq : Yf x 3 1 < 1) :
    0 ≤ Yf x 5 0 * (1 - Yf x 3 1) - Yf x 3 0 * (1 - Yf x 5 1) := by
  have hCR := h38_dom hF
  have hR := Minimality.G10DUWire.notRupert_of_coreRest hCR
  have hm := Minimality.G13Assembly2.coreRest_mirror hCR hR
  obtain ⟨a3, b3, c3⟩ := Minimality.G13Q.yf_pi24_swapQ F 3 3 rfl
  obtain ⟨a4, b4, c4⟩ := Minimality.G13Q.yf_pi24_swapQ F 4 5 rfl
  have hr' : 1 < Yf (x ∘ Minimality.T24.Sym.pi24) 3 1 := by rw [b3]; exact h38_hr hF
  have hq' : Yf (x ∘ Minimality.T24.Sym.pi24) 3 2 < 1 := by rw [c3]; exact hq
  have := (Minimality.A8.tail_cuts hm hr' hq').1
  rw [a4, c3, a3, c4] at this
  exact this

end

/-! ## copies from A37 -/

section
variable (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
include F

theorem coords_comb_h (hF : H38Facts x F s t) :
    Yf x 3 0 = 1 + s * (Yf x 4 0 - 1) + t * (Yf x 5 0 - 1) ∧
    Yf x 3 1 = s * Yf x 4 1 + t * Yf x 5 1 ∧
    Yf x 3 2 = s * Yf x 4 2 + t * Yf x 5 2 := by
  have hx3 := h38_hx3 hF
  have hs := h38_hs hF
  have ht := h38_ht hF
  have h : x 3 = x 0 + s • (x 4 - x 0) + t • (x 5 - x 0) := by
    calc x 3 = x 0 + (x 3 - x 0) := by abel
      _ = _ := by rw [hx3]; abel
  obtain ⟨m0, m2⟩ := Minimality.AxM.lemM F hs ht hx3
  have m6 := Minimality.Type24.oblX6_comb h
  rw [obl6_zero F] at m6
  obtain ⟨a3, a4, a5⟩ := (yf_obl F 3)
  obtain ⟨b3, b4, b5⟩ := (yf_obl F 4)
  obtain ⟨c3, c4, c5⟩ := (yf_obl F 5)
  refine ⟨?_, ?_, ?_⟩
  · rw [a3, b3, c3]; linarith
  · rw [a4, b4, c4]; exact m2
  · rw [a5, b5, c5]; linarith

end

section
variable (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
include F

theorem l_pos_h (hF : H38Facts x F s t) : 0 < omega4 x :=
  (Minimality.ChainTails3.cbarIn_of_coreRestDomain (h38_dom hF)).2.1

end

section
variable (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
include F

theorem n4u_yf_h (hF : H38Facts x F s t) (ht : t ≤ 1) :
    0 ≤ (Yf x 3 2 - Yf x 5 2) + omega4 x * (Yf x 5 1 - Yf x 3 1) - (Yf x 5 0 - Yf x 3 0) := by
  have h4 := n4u_nonneg_h F hF ht
  rw [Edge35.n4_expr F] at h4
  have := F.neg 4 1 (by decide)
  obtain ⟨a3, a4, a5⟩ := (yf_obl F 3)
  obtain ⟨c3, c4, c5⟩ := (yf_obl F 5)
  rw [a3, a4, a5, c3, c4, c5]
  by_contra hc; push Not at hc
  nlinarith [mul_pos (neg_pos.2 this) (neg_pos.2 hc)]

end

section
variable (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
include F

theorem K_nonneg_h (hF : H38Facts x F s t) (hq : Yf x 3 1 < 1) : 0 ≤ Kc F := by
  obtain ⟨e1, e2⟩ := Kc_eqs F
  have hm := mirror_cut_h F hF hq
  have hrd : 0 < Yf x 3 2 * Yf x 5 0 - Yf x 3 0 * Yf x 5 2 := by
    have := rd_pf_pos F
    rw [(yf_obl F 3).1, (yf_obl F 3).2.2, (yf_obl F 5).1, (yf_obl F 5).2.2]; exact this
  by_contra hK; push Not at hK
  have key : (Yf x 3 2 * Yf x 5 0 - Yf x 3 0 * Yf x 5 2) * Kc F =
      Yf x 5 0 * (1 - Yf x 3 1) - Yf x 3 0 * (1 - Yf x 5 1) := by
    linear_combination Yf x 5 0 * e1 - Yf x 3 0 * e2
  nlinarith [mul_neg_of_pos_of_neg hrd hK]

end

section
variable (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
include F

theorem ik_of_KL_h (hF : H38Facts x F s t) (hKL : Kc F ≤ Lc F) : gI x ≤ gK x := by
  by_contra hik; push Not at hik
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
  have e1 : x 0 - x 6 = (x 0 - x 1) - (x 6 - x 1) := by abel
  have e2 : x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) := by abel
  have hcap : ⟪x 0 - x 1, x 0 - x 6⟫ ≤ omega3 x * ⟪x 6 - x 1, x 6 - x 0⟫ := by
    have e3 : ⟪x 0 - x 1, x 0 - x 6⟫ = ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
      rw [← inner_sub_right]; congr 1
    have e4 : ⟪x 6 - x 1, x 6 - x 0⟫ = ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
      rw [real_inner_comm (x 6 - x 1) (x 0 - x 1), ← inner_sub_right]; congr 1
    rw [e3, e4]; linarith
  have hK : F.f 6 (x 6) ≤ F.f 6 (x 0) := by
    have h6 := c6_pos F
    unfold Kc Lc at hKL
    rw [div_le_div_iff_of_pos_right h6] at hKL
    linarith
  have hl := hl_of_fac F hCR
  have hik' : 0 < ⟪x 2 - x 1, x 6 - x 0⟫ := by
    have := real_inner_comm (x 0 - x 1) (x 2 - x 1)
    rw [e2, inner_sub_right]
    simp only [gI, gK] at hik
    linarith
  exact h38_hnl hF (Minimality.A34.ca_cut F hO hinj hw hp hr hq hwp hx3 hRH hcap hK hl hik')

end

section
variable (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
include F

theorem n2P_neg_h (hF : H38Facts x F s t) :
    ⟪F.N 2, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ < 0 := by
  obtain ⟨hd, he, hf⟩ := yf_pos' F 5 (by decide)
  have hw := w_pos (h38_dom hF)
  have e5 := f_expand F 2 5
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide), F.zero 2 5 (by decide)] at e5
  have n1 := F.neg 2 1 (by decide)
  have h35 := Minimality.ChainTails3.omega35_gt_one
    (Minimality.ChainTails3.cbarIn_of_coreRestDomain (h38_dom hF))
  have hf' : 0 < oblX6 x 5 := by rw [← (yf_obl F 5).2.2]; exact hf
  have hobl : omega5 x * Yf x 5 2 = Yf x 5 0 + Yf x 5 1 - 1 := by
    rw [(yf_obl F 5).1, (yf_obl F 5).2.1, (yf_obl F 5).2.2]; unfold omega5; field_simp
  have hfw : Yf x 5 2 < omega3 x * (Yf x 5 0 + Yf x 5 1 - 1) := by
    rw [← hobl]; nlinarith [mul_lt_mul_of_pos_right h35 hf]
  have hX : Yf x 5 2 * ((F.f 2 (x 0) - F.f 2 (x 1)) + omega3 x * (F.f 2 (x 6) - F.f 2 (x 1))) =
      (-F.f 2 (x 1)) * (Yf x 5 2 - omega3 x * (Yf x 5 0 + Yf x 5 1 - 1)) := by
    rw [F.zero 2 0 (by decide)]; linear_combination (-omega3 x) * e5
  have hneg : Yf x 5 2 * ((F.f 2 (x 0) - F.f 2 (x 1)) + omega3 x * (F.f 2 (x 6) - F.f 2 (x 1))) < 0 := by
    rw [hX]; nlinarith [mul_pos (neg_pos.2 n1) (sub_pos.2 hfw)]
  have := neg_of_mul_neg_right hneg hf.le
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub]
  exact this

end

section
variable (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
include F

theorem common_rows_h (hF : H38Facts x F s t) :
    0 ≤ ⟪x 3 - x 2, (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫ ∧
    ⟪x 0 - x 1, x 0 - x 6⟫ ≤ omega3 x * ⟪x 6 - x 1, x 6 - x 0⟫ ∧
    0 ≤ ⟪x 5 - x 0, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ ∧
    ⟪x 3 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ ∧ ⟪x 6 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ := by
  have hCR := h38_dom hF
  have hq := h38_hq hF
  obtain ⟨-, -, -, hRH⟩ := Minimality.A33Rows.crown_pack hCR (h38_hr hF)
  obtain ⟨hmr, hNP⟩ := mirror_rows hCR hq
  obtain ⟨b3, b6⟩ := Minimality.A33Rows.rows hCR (h38_hr hF)
  have e3 : ⟪x 0 - x 1, x 0 - x 6⟫ = ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  have e4 : ⟪x 6 - x 1, x 6 - x 0⟫ = ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
    rw [real_inner_comm (x 6 - x 1) (x 0 - x 1), ← inner_sub_right]; congr 1; abel
  refine ⟨hRH, ?_, hNP, b3, b6⟩
  rw [e3, e4]; linarith

end

section
variable (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
include F

theorem NP_zero_h (hF : H38Facts x F s t) (hq1 : Yf x 3 1 = 1) :
    ⟪x 5 - x 0, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ = 0 := by
  obtain ⟨-, -, hNP, b3, -⟩ := common_rows_h F hF
  have h1 : ⟪x 3 - x 2, x 5 - x 0⟫ ≤ 0 := by
    rw [show x 3 - x 2 = (x 3 - x 0) - (x 2 - x 0) by abel, inner_sub_left]; linarith
  exact Minimality.A34.aux_NP0 (x 3 - x 2) _ (x 5 - x 0) (p_pos F) (hR_q1 F hq1) h1 hNP

end

section
variable (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
include F

theorem pview_close_h (hF : H38Facts x F s t) (hq1 : Yf x 3 1 = 1) (he : Yf x 5 1 ≤ 1)
    (hz6 : 0 < ⟪x 6 - x 1, x 5 - x 0⟫) : False := by
  have hCR := h38_dom hF
  have hO : OB1 x := hCR.1
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hw := w_pos hCR
  have hp := p_pos F
  have hwp := w_mul_p F
  have hr_eq : Yf x 3 2 = omega3 x * Yf x 3 0 := by linarith
  have hr1 : 1 < omega3 x * Yf x 3 0 := by rw [← hr_eq]; exact h38_hr hF
  have hx3 : x 3 - x 1 = Yf x 3 0 • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) +
      (omega3 x * Yf x 3 0) • (x 6 - x 1) := by
    rw [hxY F 3, hq1, hr_eq]
  have hx5 := hxY F 5
  have hrd : Yf x 3 0 * Yf x 5 2 < omega3 x * Yf x 3 0 * Yf x 5 0 := by
    have := rd_pf_yf F
    rw [hr_eq] at this; nlinarith [this]
  obtain ⟨hRH, hcap, hNP, b3, b6⟩ := common_rows_h F hF
  exact h38_hnl hF (Minimality.A34.pview_q1 F hO hinj hw hp hr1 hx3 hx5 he hrd hRH hcap hNP b3 b6 hz6
    (n2P_neg_h F hF) (hl_of_fac F hCR))

end

section
variable (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
include F

theorem q1_core_h (hF : H38Facts x F s t) (hq1 : Yf x 3 1 = 1) (he : Yf x 5 1 < 1) :
    Kc F < 0 ∧ 0 < Lc F ∧ gI x ≤ gK x ∧ ⟪x 6 - x 1, x 5 - x 0⟫ ≤ 0 ∧ 1 ≤ Yf x 5 0 ∧
    ⟪x 5 - x 0, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ = 0 ∧
    (Yf x 5 0 = 1 → gI x = 0 ∧ gJ x = 0 ∧ Yf x 5 2 * gY x = Yf x 5 1 * gK x) := by
  have hCR := h38_dom hF
  have hO : OB1 x := hCR.1
  have hp := p_pos F
  have hw := w_pos hCR
  have hwp := w_mul_p F
  have hr_eq : Yf x 3 2 = omega3 x * Yf x 3 0 := by linarith
  obtain ⟨E1, E2⟩ := Kc_eqs F
  obtain ⟨hd, he0, hf⟩ := yf_pos' F 5 (by decide)
  have hrd := rd_pf_yf F
  have hwd : 0 < omega3 x * Yf x 5 0 - Yf x 5 2 := by
    have : 0 < Yf x 3 0 * (omega3 x * Yf x 5 0 - Yf x 5 2) := by
      rw [hr_eq] at hrd; nlinarith [hrd]
    exact pos_of_mul_pos_right this hp.le
  have hLK : Lc F = -omega3 x * Kc F := by
    have : Yf x 3 0 * (Lc F - (-omega3 x * Kc F)) = 0 := by
      linear_combination E1 - Kc F * hr_eq - hq1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hp.ne'
    · linarith
  have hKe : (omega3 x * Yf x 5 0 - Yf x 5 2) * Kc F = -(1 - Yf x 5 1) := by
    rw [hLK] at E2; linear_combination (-1) * E2
  have hK : Kc F < 0 := by
    have : (omega3 x * Yf x 5 0 - Yf x 5 2) * Kc F < 0 := by rw [hKe]; linarith
    exact neg_of_mul_neg_right this hwd.le
  have hL : 0 < Lc F := by rw [hLK]; nlinarith [mul_pos hw (neg_pos.2 hK)]
  have hik := ik_of_KL_h F hF (by linarith)
  have hNP := NP_zero_h F hF hq1
  have hz6 : ⟪x 6 - x 1, x 5 - x 0⟫ ≤ 0 := by
    by_contra hz; push Not at hz
    exact pview_close_h F hF hq1 he.le hz
  have hz6' : ⟪x 5 - x 0, x 6 - x 1⟫ ≤ 0 := by rw [real_inner_comm]; exact hz6
  have hNP' : ⟪x 5 - x 0, x 0 - x 1⟫ + omega3 x * ⟪x 5 - x 0, x 6 - x 1⟫ = 0 := by
    rw [inner_add_right, real_inner_smul_right] at hNP; exact hNP
  rw [N_dot_A F] at hNP'
  have hi := gI_nn hO
  have hj := gJ_nn hO
  have hg := gG_pos F
  have hd1 : 1 ≤ Yf x 5 0 := by
    by_contra hc; push Not at hc
    nlinarith [mul_pos hg (sub_pos.2 hc), mul_nonneg he0.le hi, mul_nonneg hf.le hj,
      mul_nonneg hw.le (neg_nonneg.2 hz6')]
  refine ⟨hK, hL, hik, hz6, hd1, hNP, fun hd1' => ?_⟩
  have hsum : Yf x 5 1 * gI x + Yf x 5 2 * gJ x - omega3 x * ⟪x 5 - x 0, x 6 - x 1⟫ = 0 := by
    rw [hd1'] at hNP'; linarith
  have hi0 : gI x = 0 := by
    nlinarith [mul_nonneg he0.le hi, mul_nonneg hf.le hj, mul_nonneg hw.le (neg_nonneg.2 hz6'),
      mul_pos he0 hf]
  have hj0 : gJ x = 0 := by
    nlinarith [mul_nonneg he0.le hi, mul_nonneg hf.le hj, mul_nonneg hw.le (neg_nonneg.2 hz6'),
      mul_pos he0 hf]
  have hz0 : ⟪x 5 - x 0, x 6 - x 1⟫ = 0 := by
    rw [hi0, hj0] at hsum
    have : omega3 x * ⟪x 5 - x 0, x 6 - x 1⟫ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hw.ne'
  rw [N_dot_C F, hd1', hj0] at hz0
  exact ⟨hi0, hj0, by linarith⟩

end

section
variable (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
include F

theorem mix_close_h (hF : H38Facts x F s t) (ht : t ≤ 1) (hq : Yf x 3 1 < 1)
    (hpd : Yf x 3 0 < Yf x 5 0) (hqe : Yf x 5 1 < Yf x 3 1)
    (hy : 0 < ⟪x 2 - x 5, x 3 - x 5⟫) (hBu : 0 < ⟪x 2 - x 1, x 3 - x 5⟫) : HighMix x F t := by
  have hK0 := K_nonneg_h F hF hq
  have h4 := n4u_yf_h F hF ht
  have hl := l_pos_h F hF
  obtain ⟨E1, E2⟩ := Kc_eqs F
  have hα : 0 < Yf x 5 0 - Yf x 3 0 := sub_pos.2 hpd
  have hβ : 0 < Yf x 3 1 - Yf x 5 1 := sub_pos.2 hqe
  have hlb := mul_pos hl hβ
  have hγ : Yf x 5 0 - Yf x 3 0 + omega3 x * 0 < Yf x 3 2 - Yf x 5 2 := by nlinarith
  have hf : Yf x 5 2 < Yf x 3 2 := by linarith
  have hLeq : (Yf x 5 0 - Yf x 3 0) * Lc F =
      (Yf x 3 1 - Yf x 5 1) + (Yf x 3 2 - Yf x 5 2) * Kc F := by linear_combination E2 - E1
  have hLK : 0 < (Yf x 5 0 - Yf x 3 0) * (Lc F - Kc F) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hγ.le) hK0]
  have hKL : Kc F < Lc F := by
    have := pos_of_mul_pos_right hLK hα.le; linarith
  have hik := ik_of_KL_h F hF hKL.le
  refine ⟨hq, ht, hpd, hqe, hf, hKL, hK0, hik, hy, hBu, by linarith⟩

end

section
variable (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
include F

set_option maxHeartbeats 1000000 in
theorem highT_core_h (hF : H38Facts x F s t) (hq : Yf x 3 1 < 1) (ht1 : 1 ≤ t) :
    Yf x 3 0 < Yf x 5 0 ∧ Yf x 5 1 < Yf x 3 1 ∧ Yf x 5 2 < Yf x 3 2 ∧ Yf x 4 0 < 1 ∧
    Kc F < Lc F ∧ 0 ≤ Kc F ∧ gI x ≤ gK x ∧
    Yf x 4 1 + Yf x 4 2 * Kc F ≤ (1 - Yf x 4 0) * Lc F ∧
    (1 < t → Yf x 4 1 + Yf x 4 2 * Kc F < (1 - Yf x 4 0) * Lc F) := by
  have hs := h38_hs hF
  obtain ⟨hp', hq', hr'⟩ := coords_comb_h F hF
  obtain ⟨ha, hb, hc⟩ := yf_pos' F 4 (by decide)
  obtain ⟨hd, he, hf⟩ := yf_pos' F 5 (by decide)
  have hp := p_pos F
  have hr0 : 0 < Yf x 3 2 := by linarith [h38_hr hF]
  have hK0 := K_nonneg_h F hF hq
  obtain ⟨E1, E2⟩ := Kc_eqs F
  have hLlt := Lc_lt F
  have hn2 := n2M F
  have hlb := l_mul_b F
  have hlp := l_pos_h F hF
  have hqe : Yf x 5 1 < Yf x 3 1 := by
    linarith only [hq', mul_pos hs hb, mul_nonneg (sub_nonneg.2 ht1) he.le]
  have hfr : Yf x 5 2 < Yf x 3 2 := by
    linarith only [hr', mul_pos hs hc, mul_nonneg (sub_nonneg.2 ht1) hf.le]
  have g4 : s * (Yf x 4 0 * Lc F + Yf x 4 1 + Yf x 4 2 * Kc F - Lc F) = (1 - Lc F) * (1 - t) := by
    rw [hp', hq', hr'] at E1
    linear_combination E1 - t * E2
  have hle : Yf x 4 0 * Lc F + Yf x 4 1 + Yf x 4 2 * Kc F - Lc F ≤ 0 := by
    have : s * (Yf x 4 0 * Lc F + Yf x 4 1 + Yf x 4 2 * Kc F - Lc F) ≤ 0 := by
      rw [g4]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hLlt.le) (sub_nonpos.2 ht1)
    exact nonpos_of_mul_nonpos_right this hs
  have hte : t * Yf x 5 1 < 1 := by linarith only [hq, hq', mul_pos hs hb]
  have hineq : (Yf x 4 0 - 1) * Yf x 3 2 < Yf x 4 2 * Yf x 3 0 := by
    rw [hp', hr']
    linarith only [mul_pos (lt_of_lt_of_le one_pos ht1) (sub_pos.2 hn2), mul_pos hc (sub_pos.2 hte),
      mul_pos (mul_pos (lt_of_lt_of_le one_pos ht1) hb) hf]
  have hL0 : 0 < Lc F := by
    by_contra hL; push Not at hL
    have key : Yf x 3 2 * (Lc F * (Yf x 4 0 - 1) + Yf x 4 1 + Yf x 4 2 * Kc F) =
        Lc F * ((Yf x 4 0 - 1) * Yf x 3 2 - Yf x 4 2 * Yf x 3 0) + Yf x 4 1 * Yf x 3 2 +
          Yf x 4 2 * (1 - Yf x 3 1) := by
      linear_combination Yf x 4 2 * E1
    have h1 := mul_nonneg (neg_nonneg.2 hL) (sub_pos.2 hineq).le
    have h2 : Yf x 3 2 * (Lc F * (Yf x 4 0 - 1) + Yf x 4 1 + Yf x 4 2 * Kc F) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hr0.le (by linarith only [hle])
    linarith only [key, h1, h2, mul_pos hb hr0, mul_pos hc (sub_pos.2 hq)]
  have hacc : Yf x 4 1 + Yf x 4 2 * Kc F ≤ (1 - Yf x 4 0) * Lc F := by linarith only [hle]
  have hpos : 0 < Yf x 4 1 + Yf x 4 2 * Kc F := add_pos_of_pos_of_nonneg hb (mul_nonneg hc.le hK0)
  have ha1 : Yf x 4 0 < 1 := by
    by_contra h; push Not at h
    linarith only [hacc, hpos, mul_nonneg (sub_nonneg.2 h) hL0.le]
  have hca : 1 - Yf x 4 0 < Yf x 4 2 := by linarith only [hlb, mul_pos hlp hb]
  have hLK : Kc F < Lc F := by
    have : 0 < (1 - Yf x 4 0) * (Lc F - Kc F) := by
      linarith only [hacc, hb, mul_nonneg (sub_nonneg.2 hca.le) hK0]
    exact sub_pos.1 (pos_of_mul_pos_right this (sub_pos.2 ha1).le)
  have hdp : Yf x 3 0 < Yf x 5 0 := by
    have hLeq : (Yf x 5 0 - Yf x 3 0) * Lc F =
        (Yf x 3 1 - Yf x 5 1) + (Yf x 3 2 - Yf x 5 2) * Kc F := by linear_combination E2 - E1
    have : 0 < (Yf x 5 0 - Yf x 3 0) * Lc F := by
      rw [hLeq]
      exact add_pos_of_pos_of_nonneg (sub_pos.2 hqe) (mul_nonneg (sub_pos.2 hfr).le hK0)
    exact sub_pos.1 (pos_of_mul_pos_left this hL0.le)
  refine ⟨hdp, hqe, hfr, ha1, hLK, hK0, ik_of_KL_h F hF hLK.le, hacc, fun ht2 => ?_⟩
  have : s * (Yf x 4 0 * Lc F + Yf x 4 1 + Yf x 4 2 * Kc F - Lc F) < 0 := by
    rw [g4]
    exact mul_neg_of_pos_of_neg (sub_pos.2 hLlt) (sub_neg.2 ht2)
  linarith only [neg_of_mul_neg_right this hs.le]

end

section
variable (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
include F

set_option maxHeartbeats 1000000 in
theorem exc_false_h (hF : H38Facts x F s t) (ht : t ≤ 1) (hq1 : Yf x 3 1 = 1) (he1 : Yf x 5 1 = 1)
    (hpd : Yf x 3 0 < Yf x 5 0)
    (hres : 0 < ⟪x 2 - x 1, x 3 - x 5⟫ ∨ (⟪x 0 - x 1, x 2 - x 1⟫ = 0 ∧ ⟪x 2 - x 1, x 6 - x 1⟫ = 0)) :
    False := by
  have hCR := h38_dom hF
  have hO : OB1 x := hCR.1
  have hp := p_pos F
  have hw := w_pos hCR
  have hwp := w_mul_p F
  have hr_eq : Yf x 3 2 = omega3 x * Yf x 3 0 := by linarith
  obtain ⟨E1, E2⟩ := Kc_eqs F
  obtain ⟨hd, he0, hf⟩ := yf_pos' F 5 (by decide)
  have hrd := rd_pf_yf F
  rw [hq1] at E1
  rw [he1] at E2
  have hL0 : Lc F = 0 := by
    have : (Yf x 3 2 * Yf x 5 0 - Yf x 3 0 * Yf x 5 2) * Lc F = 0 := by
      linear_combination Yf x 3 2 * E2 - Yf x 5 2 * E1
    exact (mul_eq_zero.1 this).resolve_left hrd.ne'
  have hK0 : Kc F = 0 := by
    have : (Yf x 3 2 * Yf x 5 0 - Yf x 3 0 * Yf x 5 2) * Kc F = 0 := by
      linear_combination Yf x 5 0 * E1 - Yf x 3 0 * E2
    exact (mul_eq_zero.1 this).resolve_left hrd.ne'
  have hik := ik_of_KL_h F hF (by rw [hL0, hK0])
  have h4 := n4u_yf_h F hF ht
  rw [hq1, he1] at h4
  have h4' : Yf x 5 0 - Yf x 3 0 ≤ Yf x 3 2 - Yf x 5 2 := by linarith
  have hBu : ⟪x 2 - x 1, x 3 - x 5⟫ = (Yf x 3 0 - Yf x 5 0) * ⟪x 0 - x 1, x 2 - x 1⟫ +
      (Yf x 3 1 - Yf x 5 1) * ⟪x 2 - x 1, x 2 - x 1⟫ + (Yf x 3 2 - Yf x 5 2) * ⟪x 2 - x 1, x 6 - x 1⟫ := by
    rw [Minimality.A33CDE.uB_eq F, ← (yf_obl F 3).1, ← (yf_obl F 3).2.1, ← (yf_obl F 3).2.2, ← (yf_obl F 5).1,
      ← (yf_obl F 5).2.1, ← (yf_obl F 5).2.2]
  have hk := gK_nn hO
  have hi := gI_nn hO
  have hik0 : gI x = 0 ∧ gK x = 0 := by
    rcases hres with h | ⟨h1, h2⟩
    · exfalso
      rw [hBu, hq1, he1] at h
      simp only [gI, gK] at hik hk
      linarith only [h, mul_nonneg (sub_nonneg.2 h4') hk,
        mul_nonneg (sub_pos.2 hpd).le (sub_nonneg.2 hik)]
    · exact ⟨by simp [gI, h1], by simp [gK, h2]⟩
  obtain ⟨hi0, hk0⟩ := hik0
  have hNP := NP_zero_h F hF hq1
  have hNP' : ⟪x 5 - x 0, x 0 - x 1⟫ + omega3 x * ⟪x 5 - x 0, x 6 - x 1⟫ = 0 := by
    rw [inner_add_right, real_inner_smul_right] at hNP; exact hNP
  rw [N_dot_A F, N_dot_C F, hi0, hk0, he1] at hNP'
  -- crown row: g - w j >= 0
  obtain ⟨hRH, hcap, hNPP, b3, b6⟩ := common_rows_h F hF
  have hq' := h38_hq hF
  obtain ⟨hmr, -⟩ := mirror_rows hCR hq'
  have hRB : 0 ≤ ⟪x 3 - x 2, (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫ := hRH
  rw [hR_q1 F hq1, real_inner_smul_left] at hRB
  have hg := gG_pos F
  have hexp : ⟪(x 0 - x 1) + omega3 x • (x 6 - x 1), (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫ =
      gG x - omega3 x * gI x - omega3 x * gJ x - omega3 x ^ 2 * gK x := by
    have c1 := real_inner_comm (x 0 - x 1) (x 2 - x 1)
    have c2 := real_inner_comm (x 0 - x 1) (x 6 - x 1)
    have c3 := real_inner_comm (x 2 - x 1) (x 6 - x 1)
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, c2, c3,
      gG, gI, gJ, gK]; ring
  rw [hexp, hi0, hk0] at hRB
  have hgwj : 0 ≤ gG x - omega3 x * gJ x := by
    linarith only [nonneg_of_mul_nonneg_right hRB hp]
  -- wY - j > 0
  have hD := gD_pos F
  have hX := gX_pos F
  have hY := gY_pos F
  have hj := gJ_nn hO
  have hgY : gG x * gY x > gJ x ^ 2 := by
    simp only [gD, gS, hi0, hk0] at hD
    have h : 0 < gX x * (gG x * gY x - gJ x ^ 2) := by linarith only [hD]
    exact sub_pos.1 (pos_of_mul_pos_right h hX.le)
  have hmr' : gG x + gJ x ≤ omega3 x * (gY x + gJ x) := by
    simp only [gG, gJ, gY]; linarith
  have hwY : 0 < omega3 x * gY x - gJ x := by
    by_contra hc; push Not at hc
    linarith only [hgY, mul_nonneg (sub_nonneg.2 hc) hY.le, mul_nonneg (sub_nonneg.2 hc) hj,
      mul_nonneg (sub_nonneg.2 hmr') hY.le]
  have hd1 : Yf x 5 0 < 1 := by
    by_contra hc; push Not at hc
    linarith only [hNP', mul_nonneg (sub_nonneg.2 hc) hgwj, mul_pos hf hwY]
  have hz6 : 0 < ⟪x 6 - x 1, x 5 - x 0⟫ := by
    rw [real_inner_comm, N_dot_C F, hk0, he1]
    linarith only [mul_nonneg (sub_pos.2 hd1).le hj, mul_pos hf hY]
  exact pview_close_h F hF hq1 he1.le hz6

end

section
variable (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
include F

theorem high38_reduce_h (hF : H38Facts x F s t) (hO : Open38 x) :
    HighMix x F t ∨ HighT x F t ∨ HighQ1 x F t := by
  have hA33 := open38_a33_h F hF hO
  have hs := h38_hs hF
  have ht0 := h38_ht hF
  obtain ⟨hp', hq', hr'⟩ := coords_comb_h F hF
  obtain ⟨ha, hb, hc4⟩ := yf_pos' F 4 (by decide)
  obtain ⟨hd, he, hf⟩ := yf_pos' F 5 (by decide)
  have yp3 := (yf_obl F 3)
  have yp5 := (yf_obl F 5)
  -- the A33 split with cases C, D(B.u <= 0) closed, and E sorted by B.u
  have hc : ((1 < t ∨ (t = 1 ∧ ⟪x 4 - x 0, x 5 - x 0⟫ = 0 ∧ ⟪x 4 - x 0, x 2 - x 0⟫ = 0) ∨
      (t ≤ 1 ∧ 0 < ⟪x 2 - x 5, x 3 - x 5⟫ ∧ oblX0 x 3 < oblX0 x 5 ∧ oblX2 x 5 < oblX2 x 3 ∧
        0 < ⟪x 2 - x 1, x 3 - x 5⟫))) ∨
      (t ≤ 1 ∧ 0 < ⟪x 2 - x 5, x 3 - x 5⟫ ∧ oblX0 x 3 < oblX0 x 5 ∧ oblX2 x 3 = 1 ∧ oblX2 x 5 = 1 ∧
        (0 < ⟪x 2 - x 1, x 3 - x 5⟫ ∨ (⟪x 0 - x 1, x 2 - x 1⟫ = 0 ∧ ⟪x 2 - x 1, x 6 - x 1⟫ = 0))) := by
    rcases hA33 with h | h | ⟨ht, hy, hpd, hqe⟩ | ⟨ht, hy, hpd, hqe⟩ | ⟨ht, hy, hpd, hq1, he1⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact absurd (caseC_close_h F hF hO hy hpd hqe) (h38_hnl hF)
    · by_cases hB : ⟪x 2 - x 1, x 3 - x 5⟫ ≤ 0
      · exact absurd (caseDE_close_h F hF ht hO hy hpd hqe.le hB
          (fun _ => Or.inl hqe)) (h38_hnl hF)
      · exact Or.inl (Or.inr (Or.inr ⟨ht, hy, hpd, hqe, not_le.1 hB⟩))
    · right
      refine ⟨ht, hy, hpd, hq1, he1, ?_⟩
      by_cases hres : 0 < ⟪x 2 - x 1, x 3 - x 5⟫ ∨
          (⟪x 0 - x 1, x 2 - x 1⟫ = 0 ∧ ⟪x 2 - x 1, x 6 - x 1⟫ = 0)
      · exact hres
      · push Not at hres
        exact absurd (caseDE_close_h F hF ht hO hy hpd (by linarith) hres.1
          (fun _ => Or.inr (fun hh => by have := hres.2 hh.1; exact absurd hh.2 this)))
          (h38_hnl hF)
  rcases hc with hA | ⟨ht, hy, hpd, hq1, he1, hres⟩
  · rcases (h38_hq hF).lt_or_eq with hq | hq
    · -- q < 1
      rcases hA with h1 | ⟨h1, hMN, hME⟩ | ⟨ht, hy, hpd, hqe, hBu⟩
      · right; left
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := highT_core_h F hF hq h1.le
        exact ⟨hq, h1.le, c1, c2, c3, c4, c5, c6, c7, c8, c9, fun h => absurd h h1.ne'⟩
      · right; left
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := highT_core_h F hF hq h1.ge
        exact ⟨hq, h1.ge, c1, c2, c3, c4, c5, c6, c7, c8, c9, fun _ => Or.inl ⟨hMN, hME⟩⟩
      · left
        have hpd' : Yf x 3 0 < Yf x 5 0 := by rw [yp3.1, yp5.1]; exact hpd
        have hqe' : Yf x 5 1 < Yf x 3 1 := by rw [yp3.2.1, yp5.2.1]; exact hqe
        exact mix_close_h F hF ht hq hpd' hqe' hy hBu
    · -- q = 1
      right; right
      have hq1 : Yf x 3 1 = 1 := hq
      have hAe : Yf x 5 1 < 1 ∧ (t ≤ 1 → (t = 1 ∧ ⟪x 4 - x 0, x 5 - x 0⟫ = 0 ∧ ⟪x 4 - x 0, x 2 - x 0⟫ = 0) ∨
          (0 < ⟪x 2 - x 5, x 3 - x 5⟫ ∧ Yf x 3 0 < Yf x 5 0 ∧ 0 < ⟪x 2 - x 1, x 3 - x 5⟫)) := by
        rcases hA with h1 | ⟨h1, hMN, hME⟩ | ⟨ht, hy, hpd, hqe, hBu⟩
        · refine ⟨?_, fun h => absurd h (not_le.2 h1)⟩
          nlinarith [mul_pos hs hb, mul_nonneg (sub_nonneg.2 h1.le) he.le]
        · refine ⟨?_, fun _ => Or.inl ⟨h1, hMN, hME⟩⟩
          subst h1
          nlinarith [mul_pos hs hb]
        · have hpd' : Yf x 3 0 < Yf x 5 0 := by rw [yp3.1, yp5.1]; exact hpd
          have hqe' : Yf x 5 1 < Yf x 3 1 := by rw [yp3.2.1, yp5.2.1]; exact hqe
          exact ⟨by linarith, fun _ => Or.inr ⟨hy, hpd', hBu⟩⟩
      obtain ⟨hKn, hLp, hik, hz6, hd1, hNP, hdeq⟩ := q1_core_h F hF hq1 hAe.1
      exact ⟨hq1, hAe.1, hd1, hz6, hKn, hLp, hik, hNP, hdeq, hAe.2⟩
  · exfalso
    have hq1' : Yf x 3 1 = 1 := by rw [yp3.2.1]; exact hq1
    have he1' : Yf x 5 1 = 1 := by rw [yp5.2.1]; exact he1
    have hpd' : Yf x 3 0 < Yf x 5 0 := by rw [yp3.1, yp5.1]; exact hpd
    exact exc_false_h F hF ht hq1' he1' hpd' hres

end

/-! ## copies from A36 -/

theorem f2H_neg_h (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x) :
    Fv F 2 (Hh x) < 0 := by
  have hCR := h38_dom hF
  have hO1 : OB1 x := hCR.1
  have hinj := Minimality.H24.SAT.inj_of_fac F
  obtain ⟨hd, -, hfpos⟩ := yf_pos' F 5 (by decide)
  have hH := Hh_eq hd
  have hH1 := Hh_lt_one_h F hF
  have hb2 : 0 < ⟪x 5 - x 0, x 2 - x 0⟫ := by rw [real_inner_comm]; exact h38_hb2 hF
  obtain ⟨h3r, h6r⟩ := A33Rows.rows hCR (h38_hr hF)
  have hex := fun h => A33Rows.eq_add hCR (h38_hr hF) (h38_hb2 hF) h
  have hlt := b2_lt_EE F hO
  have hWne : Wn x ≠ 0 := by
    intro h; have := hF.ws3; rw [h, inner_zero_right] at this; exact lt_irrefl _ this
  have hEne : x 2 - x 0 ≠ 0 := sub_ne_zero.2 (hinj.ne (by decide))
  have hN2ne := N_ne_zero F 2
  obtain ⟨hA, hB, -, -⟩ := v012_pos_of_ob1 F hO1
  obtain ⟨d0, d2, -, -, -, -⟩ := depth_all F hO1
  have hEW : ⟪x 2 - x 0, Wn x⟫ = 0 := by
    rw [show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) by abel, inner_sub_left, d0, d2]; ring
  have hEN2 : ⟪x 2 - x 0, F.N 2⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub, F.zero 2 2 (by decide), F.zero 2 0 (by decide)]; ring
  have hWN2 : ⟪Wn x, F.N 2⟫ = 0 := by
    rw [real_inner_comm, inner_Wn F 2, n2_V025_zero F, mul_zero]
  have hNN2 : ⟪x 5 - x 0, F.N 2⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub, F.zero 2 5 (by decide), F.zero 2 0 (by decide)]; ring
  have hTN2 : 0 < ⟪x 2 - x 6, F.N 2⟫ := by
    rw [real_inner_comm, F.inner_sub, F.zero 2 2 (by decide)]; have := F.neg 2 6 (by decide); linarith
  have hTW : 0 < ⟪x 2 - x 6, Wn x⟫ := by
    exact tw_pos_h38 F hCR hF.ws3 hF.mW
  have hNW : ⟪x 5 - x 0, Wn x⟫ = Yf x 5 2 * ⟪Wn x, Wn x⟫ := NW_eq F hO1
  have hEE : 0 < ⟪x 2 - x 0, x 2 - x 0⟫ := real_inner_self_pos.2 hEne
  have hWW : 0 < ⟪Wn x, Wn x⟫ := real_inner_self_pos.2 hWne
  have hnn : 0 < ⟪F.N 2, F.N 2⟫ := real_inner_self_pos.2 hN2ne
  -- the view
  obtain ⟨v0, v2, v6⟩ := dz_vals F (Hh x)
  have hz5 : ⟪x 5 - x 1, Zv x (Hh x)⟫ = 1 := by rw [zdepth F (Hh x) 5]; exact hH
  have hZE : ⟪Zv x (Hh x), x 2 - x 0⟫ = 1 - Hh x := by
    rw [real_inner_comm, zdiff (Hh x) 2 0, v2, v0]
  have hZN : ⟪Zv x (Hh x), x 5 - x 0⟫ = 1 - Hh x := by
    rw [real_inner_comm, zdiff (Hh x) 5 0, hz5, v0]
  have hZT : ⟪Zv x (Hh x), x 2 - x 6⟫ = 0 := by
    rw [real_inner_comm, zdiff (Hh x) 2 6, v2, v6]; ring
  have o := fun m q => orth3_inner (x 2 - x 0) (Wn x) (F.N 2) m q hEne hWne hN2ne hEW hEN2 hWN2
  have k1 := o (Zv x (Hh x)) (x 5 - x 0)
  have k2 := o (Zv x (Hh x)) (x 2 - x 6)
  have k3 := o (x 2 - x 6) (x 5 - x 0)
  have k4 := o (x 5 - x 0) (x 5 - x 0)
  have hNE : ⟪x 5 - x 0, x 2 - x 0⟫ = ⟪x 5 - x 0, x 2 - x 0⟫ := rfl
  have hTE : ⟪x 2 - x 6, x 2 - x 0⟫ = chi x := inner_chi x
  have hC0 : ⟪x 2 - x 6, x 5 - x 0⟫ = ⟪x 2 - x 0, x 5 - x 0⟫ - ⟪x 6 - x 0, x 5 - x 0⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have hB0 : ⟪x 5 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ := by
    have h1 := hO.1
    have e1 : ⟪x 5 - x 2, x 5 - x 0⟫ = ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 2 - x 0, x 5 - x 0⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    linarith
  have hcm := real_inner_comm (x 2 - x 0) (x 5 - x 0)
  rw [hZN, hZE, hNW, hNN2, hcm] at k1
  rw [hZT, hTE, hZE] at k2
  rw [hC0, hTE, hNW, hNN2, hcm] at k3
  rw [hNW, hNN2, hcm] at k4
  show ⟪F.N 2, Zv x (Hh x)⟫ < 0
  rw [real_inner_comm]
  refine f2_pure (EE := ⟪x 2 - x 0, x 2 - x 0⟫) (WW := ⟪Wn x, Wn x⟫) (nn := ⟪F.N 2, F.N 2⟫)
    (f := Yf x 5 2) (zE := 1 - Hh x) (zW := ⟪Zv x (Hh x), Wn x⟫) (zn := ⟪Zv x (Hh x), F.N 2⟫)
    (chi := chi x) (TW := ⟪x 2 - x 6, Wn x⟫) (Tn := ⟪x 2 - x 6, F.N 2⟫)
    (b2 := ⟪x 2 - x 0, x 5 - x 0⟫) (b5 := ⟪x 5 - x 0, x 5 - x 0⟫)
    (C0 := ⟪x 2 - x 0, x 5 - x 0⟫ - ⟪x 6 - x 0, x 5 - x 0⟫)
    hEE hWW hnn hfpos (by linarith) ?_ ?_ ?_ ?_ hlt hB0 (by linarith) ?_ hTW hTN2
  · simpa using k1
  · simpa using k2
  · simpa using k3
  · simpa using k4
  · intro h
    exact (hex (by linarith)).1

theorem fac6_dlt_h (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (h5 : R5 x < 1)
    (hq : Yf x 3 1 = 1) (he : Yf x 5 1 < 1) (hw : omega3 x < 1) (hF6 : Fv F 6 (Hh x) ≤ 0) :
    Yf x 5 0 < Yf x 3 0 := by
  have hCR := h38_dom hF
  have hO1 : OB1 x := hCR.1
  have hr := h38_hr hF
  have hq' : Yf x 3 1 ≤ 1 := hq.le
  obtain ⟨hq1, hq0, hp, -⟩ := A33Rows.crown_pack hCR hr
  have hw0 := w_pos hCR
  have hwp := w_mul_p F
  rw [hq] at hwp
  obtain ⟨hd, he0, hf⟩ := yf_pos' F 5 (by decide)
  have hI := In1_Hh_h F hF h5
  have hh : -muG x < Hh x := hI.1
  have hα := aZ_pos F hh
  have hβ := bZ_pos F hO1 hh
  have hγ := cZ_pos F hO1 hh
  obtain ⟨r1, r2, r3⟩ := gram_rows F (Hh x)
  have hbox := hF.hD
  have g00 : Gm x 0 0 = gG x := rfl
  have g01 : Gm x 0 1 = -gI x := by simp only [gI, neg_neg]; rfl
  have g11 : Gm x 1 1 = gX x := rfl
  rw [g00, g01, g11] at hbox
  have hcrown := hcrown_of_h F hF
  rw [hq] at hcrown
  obtain ⟨hmir, hNPnn⟩ := mirror_rows hCR hq'
  -- N.P = 0
  obtain ⟨h3r, -⟩ := A33Rows.rows hCR hr
  have hwp' : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1 := by
    have := w_mul_p F; rwa [(yf_obl F 3).1, (yf_obl F 3).2.1, (yf_obl F 3).2.2] at this
  have hpd := pdec_inner F hwp' (x 5 - x 0)
  have hq1' : oblX2 x 3 = 1 := by rw [← (yf_obl F 3).2.1]; exact hq
  rw [hq1', one_mul, sub_self, zero_mul, add_zero, A33Rows.d_eq 3 2] at hpd
  have hP0 : oblX0 x 3 = Yf x 3 0 := ((yf_obl F 3).1).symm
  rw [hP0] at hpd
  have hNP0 : ⟪x 5 - x 0, Pv x⟫ = 0 := by
    have : Yf x 3 0 * ⟪x 5 - x 0, Pv x⟫ ≤ 0 := by
      rw [hpd]
      rw [real_inner_comm (x 5 - x 0), real_inner_comm (x 5 - x 0)] at *
      linarith
    exact le_antisymm (nonpos_of_mul_nonpos_right this hp) hNPnn
  have hN : x 5 - x 0 = (Yf x 5 0 - 1) • (x 0 - x 1) + Yf x 5 1 • (x 2 - x 1) + Yf x 5 2 • (x 6 - x 1) := by
    have := hxY F 5
    rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, this]; module
  have hPv : Pv x = (1 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + omega3 x • (x 6 - x 1) := by
    unfold Pv; module
  have hic := inner_comb (x := x) (Yf x 5 0 - 1) (Yf x 5 1) (Yf x 5 2) 1 0 (omega3 x)
  rw [← hN, ← hPv, hNP0] at hic
  -- facet 6
  have hBc : 0 < -F.f 6 (x 1) := neg_pos.2 (F.neg 6 1 (by decide))
  have z2 := F.zero 6 2 (by decide)
  have z3 := F.zero 6 3 (by decide)
  have z5 := F.zero 6 5 (by decide)
  have f3 := f_expand F 6 3
  have f5 := f_expand F 6 5
  rw [z2] at f3 f5
  rw [z3] at f3
  rw [z5] at f5
  have hFv := Fv_eq F 6 (Hh x)
  rw [z2] at hFv
  have hrd := Minimality.B17.rd_pf_pos F
  rw [← (yf_obl F 3).1, ← (yf_obl F 3).2.2, ← (yf_obl F 5).1, ← (yf_obl F 5).2.2] at hrd
  have hgi := gI_nn hO1
  have hgj := gJ_nn hO1
  have hgk := gK_nn hO1
  have hbox' : omega3 x * (gX x + gI x) ≤ gG x + gI x := by linarith
  have hmir' : gG x + gJ x ≤ omega3 x * (gY x + gJ x) := by
    have := hmir; unfold gG gJ gY; linarith
  have hGAC := gGY_gt F
  have hGX : gI x ^ 2 < gG x * gX x := gI_sq_lt F hO1
  exact fac6_pure_h (g := gG x) (i := gI x) (j := gJ x) (k := gK x) (X := gX x) (Y := gY x)
    (p := Yf x 3 0) (r := Yf x 3 2) (d := Yf x 5 0) (e := Yf x 5 1) (f := Yf x 5 2) (w := omega3 x)
    (α := aZ x (Hh x)) (β := bZ x (Hh x)) (γ := cZ x (Hh x))
    (Lc := F.f 6 (x 0) - F.f 6 (x 1)) (Bc := -F.f 6 (x 1)) (Kc := F.f 6 (x 6) - F.f 6 (x 1))
    (gY_pos F) hgi hgj hgk hGAC hw0 hw hp (by linarith) hr hf he
    hbox' (gX_pos F) hGX (by simpa using hcrown) hmir' (by linarith) hα hβ (by linarith) hBc
    (by rw [hq] at f3; linarith) (by linarith) (by rw [hFv] at hF6; linarith) hrd

/-! ## providers -/

/-- `H38Facts` from the full `B17Facts` (strict box): `D > 0` from the box row, `M . W <= 0` from `wsign_depths`,
`b2 < E^2` from the weak-`D` `e_row52`.  No `Open38`. -/
theorem h38_of_b17 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : B17Facts x F s t) : H38Facts x F s t := by
  have hCR := facts_dom hF
  have hr := facts_hr hF
  have hbox := Minimality.B17.boxL2_D_pos hCR (facts_boxL2 hF)
  obtain ⟨hq, -, h2, hA, -⟩ := A11.crown_data_of_rgt1 hCR hr
  obtain ⟨y30, y31, y32⟩ := yf_obl F 3
  have hq' : oblX2 x 3 ≤ 1 := by rw [← y31]; exact hq
  have hr' : 1 < oblX6 x 3 := by rw [← y32]; exact hr
  have hz := Minimality.B2Pos.e_row52 F hCR.1 hr' hq' hbox.le hA.2.1
  have hbx := facts_boxL2 hF
  have hup := facts_up hF
  have hmW : ⟪x 4 - x 0, Wn x⟫ ≤ 0 := by
    obtain ⟨-, -, -, h40, -, -⟩ := wsign_depths F hCR hbx hup
    rw [inner_sub_left]; linarith
  unfold B17Facts at hF
  obtain ⟨-, -, -, -, -, -, hs35, -, -, -, hws, hb2, h7⟩ := hF
  exact { dom := hCR, hr := hr, hq := hq, h2 := h2, b2p := hb2, h7 := h7, s35 := hs35, ws3 := hws.1,
          ws := hws.2, mW := hmW, e52 := hz, hD := hbox.le }

/-- `H38Facts` on the crown (`RN7`, `r > 1`, `a <= 1`): `D = 0`, and `b2 > 0` by `b2_pos` (`d > 1`) or `cap_rows`
(`d <= 1`); `Surv35` by `crown_surv35`. -/
theorem h38_of_crown {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2) (ha : Yf x 4 0 ≤ 1) : H38Facts x F s t := by
  have hb2 : 0 < ⟪x 5 - x 0, x 2 - x 0⟫ := by
    by_cases hd : 1 < Yf x 5 0
    · exact Minimality.B2Pos.b2_pos hCR hRN hr ha hd
    · obtain ⟨hb1, hb12, -⟩ := cap_rows hCR hRN hr (not_lt.1 hd)
      rw [real_inner_comm]; linarith
  have hF := crownFacts_of hCR hRN hr hb2 (crown_surv35 hCR hRN hr)
  have hRB := rn7_B F hRN
  have hD : omega3 x * (Gm x 1 1 - Gm x 0 1) ≤ Gm x 0 0 - Gm x 0 1 := by
    unfold A025 B025 at hRB; linarith
  exact { toCrownFacts := hF, hD := hD }

/-- the same with `b2 > 0` given (no `a <= 1`) -/
theorem h38_of_crown_b2 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2) (hb2 : 0 < ⟪x 5 - x 0, x 2 - x 0⟫) :
    H38Facts x F s t := by
  have hF := crownFacts_of hCR hRN hr hb2 (crown_surv35 hCR hRN hr)
  have hRB := rn7_B F hRN
  have hD : omega3 x * (Gm x 1 1 - Gm x 0 1) ≤ Gm x 0 0 - Gm x 0 1 := by
    unfold A025 B025 at hRB; linarith
  exact { toCrownFacts := hF, hD := hD }

/-! ## the reductions on `H38Facts` -/

theorem yu_main_h38 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x) (ht : t ≤ 1) :
    0 ≤ ⟪x 2 - x 5, x 3 - x 5⟫ ∧ (⟪x 2 - x 5, x 3 - x 5⟫ = 0 →
      t = 1 ∧ ⟪x 4 - x 0, x 5 - x 0⟫ = 0 ∧ ⟪x 4 - x 0, x 2 - x 0⟫ = 0) :=
  yu_main_h F hF hO ht

theorem high38_reduce_h38 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x) :
    HighMix x F t ∨ HighT x F t ∨ HighQ1 x F t := high38_reduce_h F hF hO

theorem f2H_neg_h38 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x) :
    Fv F 2 (Hh x) < 0 := f2H_neg_h F hF hO

theorem fac6_dlt_h38 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : H38Facts x F s t) (h5 : R5 x < 1)
    (hq : Yf x 3 1 = 1) (he : Yf x 5 1 < 1) (hw : omega3 x < 1) (hF6 : Fv F 6 (Hh x) ≤ 0) :
    Yf x 5 0 < Yf x 3 0 := fac6_dlt_h F hF h5 hq he hw hF6

example : (0 : ℝ) < 1 - 1 / 2 :=
  tw_pure (a := 1 / 10) (b := 1 / 10) (c := 1) (m := 1) (h := 1) (v := 1 / 2) (W2 := 3 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


end Minimality.H38
