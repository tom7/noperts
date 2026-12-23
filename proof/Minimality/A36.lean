module

public import Minimality.A33CDE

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
open Minimality.ResS37 Minimality.O38Pencil Minimality.A33Sec3 Minimality.O38SubC
open Minimality.H38

namespace Minimality.A36

variable {x : Fin 7 → ℝ³}

/-! ## 1. pure core of the determinant cut -/

theorem f2_pure {EE WW nn f zE zW zn chi TW Tn b2 b5 C0 : ℝ}
    (hEE : 0 < EE) (hWW : 0 < WW) (hnn : 0 < nn) (hf : 0 < f) (hzE : 0 < zE)
    (hk1 : zE = zE * b2 / EE + zW * (f * WW) / WW + zn * 0 / nn)
    (hk2 : 0 = zE * chi / EE + zW * TW / WW + zn * Tn / nn)
    (hk3 : C0 = chi * b2 / EE + TW * (f * WW) / WW + Tn * 0 / nn)
    (hk4 : b5 = b2 * b2 / EE + f * WW * (f * WW) / WW + 0 * 0 / nn)
    (hA0 : b2 < EE) (hB0 : b5 ≤ b2) (hC0 : 0 ≤ C0) (hex : C0 = 0 → b5 < b2)
    (hTW : 0 < TW) (hTn : 0 < Tn) : zn < 0 := by
  have k1' : zE * (EE - b2) = zW * f * EE := by
    field_simp at hk1; nlinarith only [hk1, hnn]
  have k3' : C0 * EE = chi * b2 + TW * f * EE := by
    field_simp at hk3; nlinarith only [hk3, hnn]
  have k4' : b5 * EE = b2 ^ 2 + f ^ 2 * WW * EE := by
    field_simp at hk4; nlinarith only [hk4, hnn]
  have hzW : 0 < zW := by
    have : 0 < zW * f * EE := by rw [← k1']; exact mul_pos hzE (by linarith)
    have h2 : 0 < zW * (f * EE) := by linarith only [this]
    by_contra hc; push Not at hc; nlinarith only [mul_pos hf hEE, this, hc, hf, hEE]
  have hS : 0 < zE * chi * WW + zW * TW * EE := by
    by_cases hchi : 0 ≤ chi
    · have := mul_nonneg (mul_nonneg hzE.le hchi) hWW.le
      have := mul_pos (mul_pos hzW hTW) hEE
      linarith
    · push Not at hchi
      have a1 : zW * f * EE = zE * (EE - b2) := k1'.symm
      have a2 : TW * f * EE = C0 * EE - chi * b2 := by linarith
      have a3 : f ^ 2 * WW * EE = b5 * EE - b2 ^ 2 := by linarith
      have hΔ : 0 < (EE - b2) * C0 - (b2 - b5) * chi := by
        rcases hC0.lt_or_eq with h | h
        · linarith only [mul_pos (sub_pos.2 hA0) h, mul_nonneg (sub_nonneg.2 hB0) (neg_nonneg.2 hchi.le), hA0, h, hB0, hchi]
        · have := hex h.symm
          nlinarith only [mul_pos (sub_pos.2 this) (neg_pos.2 hchi), this, hchi, hA0, hC0]
      have key : (zE * chi * WW + zW * TW * EE) * f ^ 2 * EE =
          zE * ((EE - b2) * C0 - (b2 - b5) * chi) * EE := by
        calc (zE * chi * WW + zW * TW * EE) * f ^ 2 * EE
            = zE * chi * (f ^ 2 * WW * EE) + (zW * f * EE) * (TW * f * EE) := by ring
          _ = zE * chi * (b5 * EE - b2 ^ 2) + (zE * (EE - b2)) * (C0 * EE - chi * b2) := by rw [a3, a1, a2]
          _ = _ := by ring
      have h3 : 0 < zE * ((EE - b2) * C0 - (b2 - b5) * chi) * EE := by positivity
      rw [← key] at h3
      have : 0 < f ^ 2 * EE := by positivity
      by_contra hc
      push Not at hc
      have := mul_nonneg (neg_nonneg.2 hc) this.le
      linarith
  have e2 : 0 = (zE * chi * WW + zW * TW * EE) * nn + zn * Tn * (EE * WW) := by
    have h : (zE * chi / EE + zW * TW / WW + zn * Tn / nn) * (EE * WW * nn) =
        (zE * chi * WW + zW * TW * EE) * nn + zn * Tn * (EE * WW) := by
      field_simp
    rw [← h, ← hk2]; ring
  by_contra hc
  push Not at hc
  have := mul_pos hS hnn
  have := mul_nonneg (mul_nonneg hc hTn.le) (mul_pos hEE hWW).le
  linarith

/-! ## 2. the determinant cut -/

private theorem inner_chi (x : Fin 7 → ℝ³) : ⟪x 2 - x 6, x 2 - x 0⟫ = chi x := by
  have e1 : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
  have e2 : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
  have g : ∀ a b c : ℝ³, ⟪b - c, b - a⟫ = ⟪b, b⟫ - ⟪b, a⟫ - ⟪c, b⟫ + ⟪c, a⟫ := by
    intro a b c; simp only [inner_sub_left, inner_sub_right]; ring
  rw [e1, e2, g]
  have c1 := real_inner_comm (x 0 - x 1) (x 2 - x 1)
  have c2 := real_inner_comm (x 0 - x 1) (x 6 - x 1)
  have c3 := real_inner_comm (x 2 - x 1) (x 6 - x 1)
  unfold chi gX gI gK gJ
  linarith

theorem tw_pure {a b c m h v W2 : ℝ} (hc : 0 < c) (hW2 : 0 < W2) (hWW : W2 = m * h + v)
    (hm : a + b - 1 < c * m) (hs : 0 < a + b + c - 1) (hM : (a + b - 1) * h + c * v ≤ 0) : 0 < h - v := by
  have h1 : 0 < h := by
    by_contra hn
    push Not at hn
    nlinarith only [mul_nonneg (sub_nonneg.2 hm.le) (neg_nonneg.2 hn), mul_pos hc hW2, hM, hm, hn,
      hc, hW2, hWW]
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
  linarith only [this, e2, e6]

theorem f2H_neg (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x) :
    Fv F 2 (Hh x) < 0 := by
  have hCR := h38_dom hF
  have hO1 : OB1 x := hCR.1
  have hinj := Minimality.H24.SAT.inj_of_fac F
  obtain ⟨hd, -, hfpos⟩ := yf_pos' F 5 (by decide)
  have hH := Hh_eq hd
  have hH1 := Hh_lt_one F hF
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
    hEE hWW hnn hfpos (by linarith only [hH1, h6r]) ?_ ?_ ?_ ?_ hlt hB0 (by linarith only [hH1, h6r]) ?_ hTW hTN2
  · simpa using k1
  · simpa using k2
  · simpa using k3
  · simpa using k4
  · intro h
    exact (hex (by linarith only [h, h6r])).1

/-! ## 3. facet-6 exception: `d < p` (pure core) -/

set_option maxHeartbeats 1000000 in
theorem fac6_pure {g i j k X Y p r d e f w α β γ Lc Bc Kc : ℝ}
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

/-! ## 4. facet-6 exception: geometric wrapper -/

theorem gGY_gt (F : S0xFac 9 s0x_S24 x) : gJ x ^ 2 < gG x * gY x := by
  by_contra hS
  push Not at hS
  set V : ℝ³ := gY x • (x 0 - x 1) + gJ x • (x 6 - x 1) with hV
  have hVV : ⟪V, V⟫ = gY x * (gY x * gG x - gJ x ^ 2) := by
    simp only [hV, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (x 0 - x 1) (x 6 - x 1)]
    simp only [gJ, gY, gG]
    have : ⟪x 6 - x 1, x 6 - x 1⟫ = gY x := rfl
    ring
  have h0 : ⟪V, V⟫ ≤ 0 := by
    rw [hVV]; exact mul_nonpos_of_nonneg_of_nonpos (gY_pos F).le (by nlinarith)
  have hV0 : V = 0 := inner_self_eq_zero.1 (le_antisymm h0 real_inner_self_nonneg)
  have hd : det3 V (x 2 - x 1) (x 6 - x 1) = gY x * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := by
    simp only [hV, det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hV0] at hd
  have : det3 (0 : ℝ³) (x 2 - x 1) (x 6 - x 1) = 0 := by simp [det3_expand]
  rw [this] at hd
  exact (mul_ne_zero (gY_pos F).ne' (det3_e026_ne F)) hd.symm

theorem gI_sq_lt (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) : gI x ^ 2 < gG x * gX x := by
  have hcs := cs_strict F hO
  simp only [gI, gG, gX]; nlinarith

theorem fac6_dlt (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (h5 : R5 x < 1)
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
  have hI := In1_Hh F hF h5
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
  have hcrown := hcrown_of F hF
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
  exact fac6_pure (g := gG x) (i := gI x) (j := gJ x) (k := gK x) (X := gX x) (Y := gY x)
    (p := Yf x 3 0) (r := Yf x 3 2) (d := Yf x 5 0) (e := Yf x 5 1) (f := Yf x 5 2) (w := omega3 x)
    (α := aZ x (Hh x)) (β := bZ x (Hh x)) (γ := cZ x (Hh x))
    (Lc := F.f 6 (x 0) - F.f 6 (x 1)) (Bc := -F.f 6 (x 1)) (Kc := F.f 6 (x 6) - F.f 6 (x 1))
    (gY_pos F) hgi hgj hgk hGAC hw0 hw hp (by linarith) hr hf he
    hbox' (gX_pos F) hGX (by simpa using hcrown) hmir' (by linarith only [hic, r2, r3]) hα hβ (by linarith only [hic, r2, r3]) hBc
    (by rw [hq] at f3; linarith only [f3, f5, hF6]) (by linarith only [f3, f5, hF6]) (by rw [hFv] at hF6; linarith only [f3, f5, hF6]) hrd

/-! ## 5. the sharpened reduction and residue -/

/-- the facet-6 exception, with `R5 < 1` and the new cut `d < p`. -/
def RedC2 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  RedC x F ∧ R5 x < 1 ∧ Yf x 5 0 < Yf x 3 0

theorem redC2_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hC : RedC x F)
    (h5 : R5 x < 1) : RedC2 x F :=
  ⟨hC, h5, fac6_dlt F hF h5 hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.2⟩

/-- A30 (10) with the `chi` disjunct removed and the facet-6 exception sharpened. -/
theorem open38_reduce_v2 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : B17Facts x F s t) (hO : Open38 x) :
    RedA x ∨ RedC2 x F ∨ RedD x F t := by
  rcases O38SubC.open38_reduce_full F hF hO with h | h | h | h
  · exact Or.inl h
  · exact absurd (f2H_neg F (h38Facts_of_b17 hF) hO) (not_lt.2 h.2)
  · by_cases h5 : R5 x < 1
    · exact Or.inr (Or.inl (redC2_of F (h38Facts_of_b17 hF) h h5))
    · exact Or.inl (not_lt.1 h5)
  · exact Or.inr (Or.inr h)

/-- `Open38Res'` with `RedB` removed and `RedC` replaced by `RedC2`; the mixed edge-35 alternative
(`p < d`) then pairs with `RedA` or `RedD` only. -/
def Open38Res2 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  B17Facts x F s t ∧ Open38 x ∧
  ⟪x 3 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ ∧ ⟪x 6 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ ∧
  (((1 < t ∨ (t = 1 ∧ ⟪x 4 - x 0, x 5 - x 0⟫ = 0 ∧ ⟪x 4 - x 0, x 2 - x 0⟫ = 0)) ∧
      (RedA x ∨ RedC2 x F ∨ RedD x F t)) ∨
   ((t ≤ 1 ∧ 0 < ⟪x 2 - x 5, x 3 - x 5⟫ ∧ oblX0 x 3 < oblX0 x 5 ∧ oblX2 x 5 < oblX2 x 3 ∧
        0 < ⟪x 2 - x 1, x 3 - x 5⟫) ∧ (RedA x ∨ RedD x F t)) ∨
   ((t ≤ 1 ∧ 0 < ⟪x 2 - x 5, x 3 - x 5⟫ ∧ oblX0 x 3 < oblX0 x 5 ∧ oblX2 x 3 = 1 ∧ oblX2 x 5 = 1 ∧
      (0 < ⟪x 2 - x 1, x 3 - x 5⟫ ∨ (⟪x 0 - x 1, x 2 - x 1⟫ = 0 ∧ ⟪x 2 - x 1, x 6 - x 1⟫ = 0))) ∧
    (RedA x ∨ RedD x F t)))

/-- `RedC2` is incompatible with `p < d`. -/
theorem redC2_pd_false (F : S0xFac 9 s0x_S24 x) (hC : RedC2 x F) (hpd : oblX0 x 3 < oblX0 x 5) : False := by
  have h3 := (yf_obl F 3).1
  have h5 := (yf_obl F 5).1
  have := hC.2.2
  linarith

theorem open38Res2_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : A33CDE.Open38Res' x F s t) :
    Open38Res2 x F s t := by
  obtain ⟨hF, hO, h3, h6, hc⟩ := h
  refine ⟨hF, hO, h3, h6, ?_⟩
  have hred := open38_reduce_v2 F hF hO
  rcases hc with ⟨hA, -⟩ | ⟨hA, -⟩
  · rcases hA with h1 | h1 | ⟨ht, hy, hpd, hqe, hB⟩
    · exact Or.inl ⟨Or.inl h1, hred⟩
    · exact Or.inl ⟨Or.inr h1, hred⟩
    · refine Or.inr (Or.inl ⟨⟨ht, hy, hpd, hqe, hB⟩, ?_⟩)
      rcases hred with r | r | r
      · exact Or.inl r
      · exact absurd (redC2_pd_false F r hpd) id
      · exact Or.inr r
  · refine Or.inr (Or.inr ⟨hA, ?_⟩)
    rcases hred with r | r | r
    · exact Or.inl r
    · exact absurd (redC2_pd_false F r hA.2.2.1) id
    · exact Or.inr r

/-- `ResOpen38` follows from `Open38Res2 → False`. -/
theorem resOpen38_of_res2 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : Open38Res2 x F s t → False) :
    ResOpen38 x F s t :=
  A33CDE.resOpen38_of_res' F (fun h' => h (open38Res2_of F h'))

end Minimality.A36
