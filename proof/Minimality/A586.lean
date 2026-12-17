module

public import Minimality.A583
public import Minimality.Cell2Tie

/-!
# A586: four of the five `OpenA583` conjuncts (Carbon A586, w727/A586.md), referee version

* `a586_n3_neg` (1a): `⟪N3, V025⟫ < 0` from `d ≤ 1`, `⟪N5, V025⟫ > 0`, OB1.
* `a586_n7_pos` (1b): `0 < ⟪N7, V025⟫` from `⟪N4, V025⟫ < 0`, `⟪N1, V025⟫ > 0`, `CbarIn`.
* `a586_not_double` (5): `¬ (h3 = 1 ∧ h6 = 1)`.
* `a586_tie46` (4): `h4 = h6` tie-break, from `PD`, `F1 > 0`, `α < 0`, `c > 1`, `B + δ > 0`.
-/

@[expose] public section

namespace Minimality.A586

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.FootView126
  Minimality.FootView025 Minimality.LC126Red Minimality.TailK2Close Minimality.T24.ResidueRows
  Minimality.T24.TailCerts Minimality.TailR0Cells Minimality.H24K.SAT Minimality.Frame Minimality.CoverOB1
  Minimality.T24.Corner Minimality.T24.Sym Minimality.C2Tie Minimality.A583
  Minimality.FootView012b

variable {x : Fin 7 → ℝ³}

/-! ### Pure algebra -/

theorem p1a {A B d e f dl o5 : ℝ} (hAB : 0 < A + B) (hd : d ≤ 1) (h5 : 0 < A * o5 + dl)
    (hf : 0 < f) (ho : f * o5 = d + e - 1) : 0 < A * e + B * (1 - d) + f * dl := by
  have key : A * e + B * (1 - d) + f * dl = f * (A * o5 + dl) + (A + B) * (1 - d) := by
    linear_combination (-A) * ho
  rw [key]
  nlinarith [mul_pos hf h5, mul_nonneg hAB.le (sub_nonneg.2 hd)]

theorem p1b {A B dl o3 o4 o5 : ℝ} (ho5 : 0 < o5) (h35 : 1 < o3 * o5)
    (hD : 0 ≤ o3 * o4 * o5 - o3 - o4 - o5 - 2)
    (hF1 : 0 < A * (o5 + 1) + (o4 + 1) * dl - B * (o4 * o5 - 1)) (hN1 : 0 < B * o5 - dl) :
    0 < (o5 + 1) * (A * o3 - B) + (1 + o3) * (dl - A) := by
  have key : (o5 + 1) * ((o5 + 1) * (A * o3 - B) + (1 + o3) * (dl - A)) =
      (o3 * o5 - 1) * (A * (o5 + 1) + (o4 + 1) * dl - B * (o4 * o5 - 1)) +
        (o3 * o4 * o5 - o3 - o4 - o5 - 2) * (B * o5 - dl) := by ring
  have h1 : 0 < (o3 * o5 - 1) * (A * (o5 + 1) + (o4 + 1) * dl - B * (o4 * o5 - 1)) :=
    mul_pos (by linarith) hF1
  have h2 : 0 ≤ (o3 * o4 * o5 - o3 - o4 - o5 - 2) * (B * o5 - dl) := mul_nonneg hD hN1.le
  have h3 : 0 < (o5 + 1) * ((o5 + 1) * (A * o3 - B) + (1 + o3) * (dl - A)) := by rw [key]; linarith
  exact (pos_iff_pos_of_mul_pos h3).1 (by linarith)

theorem pF1 {A B dl b f O4 O5 o4 o5 : ℝ} (ho4b : o4 * b = O4) (ho5f : o5 * f = O5) :
    A * b * (O5 + f) + B * (b * f - O4 * O5) + (b + O4) * f * dl =
      b * f * (A * (o5 + 1) + (o4 + 1) * dl - B * (o4 * o5 - 1)) := by
  subst ho4b ho5f; ring

/-- Carbon's `PD_gamma`: the foot-view coordinates `α = ⟨x0 - x1, V⟩`, `γ = ⟨x6 - x1, V⟩`. -/
theorem pd_gamma {G00 G11 G22 g01 g02 g12 f o5 : ℝ}
    (hD01 : 0 < G00 * G11 - g01 ^ 2) (hf : 0 < f)
    (hdet : 0 < G00 * G11 * G22 + 2 * g01 * g02 * g12 - G00 * g12 ^ 2 - G11 * g02 ^ 2 - G22 * g01 ^ 2)
    (hAB : 0 < (G11 - g01) + (G00 - g01)) :
    (-(f * ((G11 - g01) * o5 + ((-g02) - (-g12))))) * g02 +
        (-(f * ((G00 - g01) * o5 - ((-g02) - (-g12))))) * g12 +
        (-(f * ((G11 - g01) + (G00 - g01)))) * G22 <
      o5 * (-((-(f * ((G11 - g01) * o5 + ((-g02) - (-g12))))) * G00 +
        (-(f * ((G00 - g01) * o5 - ((-g02) - (-g12))))) * g01 +
        (-(f * ((G11 - g01) + (G00 - g01)))) * g02)) := by
  set A := G11 - g01 with hA
  set B := G00 - g01 with hB
  set dl := (-g02) - (-g12) with hdl
  set D01 := G00 * G11 - g01 ^ 2 with hD
  set N := A * (-g02) + B * (-g12) with hN
  set T := G22 * (A + B) - dl ^ 2 with hT
  have hDT : D01 * T - N ^ 2 = (A + B) * (G00 * G11 * G22 + 2 * g01 * g02 * g12 - G00 * g12 ^ 2 -
      G11 * g02 ^ 2 - G22 * g01 ^ 2) := by
    simp only [hD, hN, hT, hA, hB, hdl]; ring
  have hDT' : 0 < D01 * T - N ^ 2 := by rw [hDT]; exact mul_pos hAB hdet
  have hq : 0 < D01 * o5 ^ 2 - 2 * N * o5 + T := by
    have e : D01 * (D01 * o5 ^ 2 - 2 * N * o5 + T) = (D01 * o5 - N) ^ 2 + (D01 * T - N ^ 2) := by ring
    have : 0 < D01 * (D01 * o5 ^ 2 - 2 * N * o5 + T) := by rw [e]; nlinarith [sq_nonneg (D01 * o5 - N)]
    exact (pos_iff_pos_of_mul_pos this).1 hD01
  have e2 : o5 * (-((-(f * (A * o5 + dl))) * G00 + (-(f * (B * o5 - dl))) * g01 + (-(f * (A + B))) * g02)) -
      ((-(f * (A * o5 + dl))) * g02 + (-(f * (B * o5 - dl))) * g12 + (-(f * (A + B))) * G22) =
      f * (D01 * o5 ^ 2 - 2 * N * o5 + T) := by
    simp only [hD, hN, hT, hA, hB, hdl]; ring
  have := mul_pos hf hq
  linarith

/-- Theorem 4, pure form. -/
theorem p4 {a b c o4 o5 A B dl α γ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 1 < c) (ho5 : 0 < o5)
    (hα : α < 0) (hγ : γ < o5 * (-α)) (htie : (a + b) * α + (c - 1) * γ = 0)
    (ho4b : o4 * b = a + c - 1) (hF1 : 0 < A * (o5 + 1) + (o4 + 1) * dl - B * (o4 * o5 - 1))
    (hBd : 0 < B + dl) :
    0 < b * A - a * B + (c - 1) * dl := by
  have hg : 0 < γ := by
    have h1 : 0 < (c - 1) * γ := by nlinarith
    exact (pos_iff_pos_of_mul_pos h1 |>.1 (by linarith))
  have hY : 0 < (c - 1) * o5 - (a + b) := by
    have h1 : (a + b) * (-α) = (c - 1) * γ := by linarith
    have h2 : (c - 1) * γ < (c - 1) * (o5 * (-α)) := mul_lt_mul_of_pos_left hγ (by linarith)
    by_contra hcon
    push Not at hcon
    nlinarith [mul_nonneg (neg_nonneg.2 hcon) (neg_nonneg.2 hα.le)]
  have key : (o5 + 1) * (b * A - a * B + (c - 1) * dl) =
      b * (A * (o5 + 1) + (o4 + 1) * dl - B * (o4 * o5 - 1)) +
        ((c - 1) * o5 - (a + b)) * (B + dl) := by
    linear_combination (B * o5 - dl) * ho4b
  have h3 : 0 < (o5 + 1) * (b * A - a * B + (c - 1) * dl) := by
    rw [key]; nlinarith [mul_pos hb hF1, mul_pos hY hBd]
  exact (pos_iff_pos_of_mul_pos h3).1 (by linarith)

/-! ### Geometry -/

theorem a586_inner_Yf (F : S0xFac 9 s0x_S24 x) (i : Fin 7) :
    ⟪x i - x 1, V025 x⟫ = Yf x i 0 * ⟪x 0 - x 1, V025 x⟫ + Yf x i 1 * ⟪x 2 - x 1, V025 x⟫ +
      Yf x i 2 * ⟪x 6 - x 1, V025 x⟫ := by
  have hE := frameE_det_ne_of_fac F
  have h3 := Minimality.Frame.frame_eq x 1 0 2 6 hE i
  have hsub : x i - x 1 = Yf x i 0 • (x 0 - x 1) + Yf x i 1 • (x 2 - x 1) + Yf x i 2 • (x 6 - x 1) := by
    rw [sub_eq_iff_eq_add']; simpa [Yf, Minimality.TailR0Cells.emb_frameE_eq] using h3
  rw [hsub, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left]

theorem gram_comb (x : Fin 7 → ℝ³) (u0 u1 u2 w0 w1 w2 : ℝ) :
    ⟪u0 • (x 0 - x 1) + u1 • (x 2 - x 1) + u2 • (x 6 - x 1),
      w0 • (x 0 - x 1) + w1 • (x 2 - x 1) + w2 • (x 6 - x 1)⟫ =
    u0 * w0 * Gm x 0 0 + u1 * w1 * Gm x 1 1 + u2 * w2 * Gm x 2 2 + (u0 * w1 + u1 * w0) * Gm x 0 1 +
      (u0 * w2 + u2 * w0) * Gm x 0 2 + (u1 * w2 + u2 * w1) * Gm x 1 2 := by
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := rfl
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  have g22 : Gm x 2 2 = ⟪x 6 - x 1, x 6 - x 1⟫ := rfl
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := rfl
  have g12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := rfl
  have c01 : ⟪x 2 - x 1, x 0 - x 1⟫ = ⟪x 0 - x 1, x 2 - x 1⟫ := real_inner_comm _ _
  have c02 : ⟪x 6 - x 1, x 0 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have c12 : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, c01, c02, c12,
    g00, g11, g22, g01, g02, g12]
  ring

theorem gm_det_pos' (F : S0xFac 9 s0x_S24 x) :
    0 < Gm x 0 0 * Gm x 1 1 * Gm x 2 2 + 2 * Gm x 0 1 * Gm x 0 2 * Gm x 1 2 - Gm x 0 0 * Gm x 1 2 ^ 2 -
      Gm x 1 1 * Gm x 0 2 ^ 2 - Gm x 2 2 * Gm x 0 1 ^ 2 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hG : Matrix.transpose (frameE x 1 0 2 6) * frameE x 1 0 2 6 = Gm x := by
    ext a b'; simp [Gm, frameGram, Matrix.mul_apply, Fin.sum_univ_three, frameE, PiLp.inner_apply]; ring
  have hdet_pos : 0 < (Gm x).det := by
    rw [← hG, Matrix.det_mul, Matrix.det_transpose]; exact mul_self_pos.mpr hE
  have hs10 : Gm x 1 0 = Gm x 0 1 := by
    simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 1) 0).symm
  have hs20 : Gm x 2 0 = Gm x 0 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 0).symm
  have hs21 : Gm x 2 1 = Gm x 1 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 1).symm
  have : (Gm x).det = Gm x 0 0 * Gm x 1 1 * Gm x 2 2 + 2 * Gm x 0 1 * Gm x 0 2 * Gm x 1 2 -
      Gm x 0 0 * Gm x 1 2 ^ 2 - Gm x 1 1 * Gm x 0 2 ^ 2 - Gm x 2 2 * Gm x 0 1 ^ 2 := by
    rw [Matrix.det_fin_three, hs10, hs20, hs21]; ring
  rw [← this]; exact hdet_pos

theorem pos_of_mul {k y : ℝ} (hk : 0 < k) (h : 0 < k * y) : 0 < y := (pos_iff_pos_of_mul_pos h).1 hk

theorem a586_n5 (F : S0xFac 9 s0x_S24 x) (h : 0 < ⟪F.N 5, V025 x⟫) :
    0 < A025 x * o5_of x + delta012 x := by
  rw [tie_n5_V025_eq] at h
  have hf := yf52_pos F
  have hn := F.neg 5 0 (by decide)
  have hk : 0 < -(Yf x 5 2) * F.f 5 (x 0) := by nlinarith
  exact pos_of_mul hk h

theorem a586_n1 (F : S0xFac 9 s0x_S24 x) (h : 0 < ⟪F.N 1, V025 x⟫) :
    0 < B025 x * o5_of x - delta012 x := by
  rw [tie_n1_V025_eq] at h
  have hf := yf52_pos F
  have hn := F.neg 1 2 (by decide)
  have hk : 0 < -(Yf x 5 2) * F.f 1 (x 2) := by nlinarith
  exact pos_of_mul hk h

theorem o5f (F : S0xFac 9 s0x_S24 x) : Yf x 5 2 * o5_of x = Yf x 5 0 + Yf x 5 1 - 1 := by
  have hf := (yf52_pos F).ne'
  rw [o5_of]; field_simp

theorem n3_coef (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 3, V025 x⟫ = (A025 x * Yf x 5 1 + B025 x * (1 - Yf x 5 0) + Yf x 5 2 * delta012 x) *
      F.f 3 (x 2) := by
  have ev35 := fac_eval_Yf F 3 5
  rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at ev35
  have ho := o5f F
  have e0 : ⟪F.N 3, x 0 - x 1⟫ = F.f 3 (x 0) - F.f 3 (x 1) := (F.hN 3 _ _).symm
  have e2 : ⟪F.N 3, x 2 - x 1⟫ = F.f 3 (x 2) - F.f 3 (x 1) := (F.hN 3 _ _).symm
  have e6 : ⟪F.N 3, x 6 - x 1⟫ = F.f 3 (x 6) - F.f 3 (x 1) := (F.hN 3 _ _).symm
  have z0 := F.zero 3 0 (by decide)
  rw [V025_eq, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, e0, e2, e6, z0]
  linear_combination (A025 x + B025 x) * ev35 +
    ((A025 x + B025 x) * F.f 3 (x 1) - B025 x * F.f 3 (x 2)) * ho

theorem a586_n3_neg (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hd : Yf x 5 0 ≤ 1)
    (h5 : 0 < ⟪F.N 5, V025 x⟫) : ⟪F.N 3, V025 x⟫ < 0 := by
  have hv := v012_pos_of_ob1 F hO
  have hAB : 0 < A025 x + B025 x := by have := hv.1; have := hv.2.1; unfold A025 B025; linarith
  have hc := p1a hAB hd (a586_n5 F h5) (yf52_pos F) (o5f F)
  rw [n3_coef]
  exact mul_neg_of_pos_of_neg hc (F.neg 3 2 (by decide))

theorem a586_f1_pos (F : S0xFac 9 s0x_S24 x) (hb : 0 < Yf x 4 1) (hn4 : ⟪F.N 4, V025 x⟫ < 0) :
    0 < A025 x * (o5_of x + 1) + (omega4 x + 1) * delta012 x -
      B025 x * (omega4 x * o5_of x - 1) := by
  have hf := yf52_pos F
  have e := ChainTails.n4_V025_eq F hb hf
  dsimp only at e
  have hk4 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have ho4b : omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := by
    rw [omega4_yf F]; field_simp
  have ho5f' : o5_of x * Yf x 5 2 = Yf x 5 0 + Yf x 5 1 - 1 := by rw [mul_comm]; exact o5f F
  have hX := pF1 (A := A025 x) (B := B025 x) (dl := delta012 x) ho4b ho5f'
  rw [hX] at e
  rw [e] at hn4
  have hk : 0 < (-F.f 4 (x 1)) / Yf x 4 1 := div_pos hk4 hb
  have : 0 < (-F.f 4 (x 1)) / Yf x 4 1 * (Yf x 4 1 * Yf x 5 2 * (A025 x * (o5_of x + 1) +
      (omega4 x + 1) * delta012 x - B025 x * (omega4 x * o5_of x - 1))) := by
    nlinarith
  have h2 := pos_of_mul hk this
  exact pos_of_mul (mul_pos hb hf) h2

theorem a586_n7_pos (F : S0xFac 9 s0x_S24 x) (hC : T24.CbarIn x) (hb : 0 < Yf x 4 1)
    (hn4 : ⟪F.N 4, V025 x⟫ < 0) (h1 : 0 < ⟪F.N 1, V025 x⟫) : 0 < ⟪F.N 7, V025 x⟫ := by
  have hF1 := a586_f1_pos F hb hn4
  have hN1 := a586_n1 F h1
  have h5 : omega5 x = o5_of x := (o5_of_eq F).symm
  have hD := hC.2.2.2
  have hoo := Minimality.ChainTails3.omega35_gt_one hC
  have hp := p1b (A := A025 x) (B := B025 x) (dl := delta012 x) (o5_of_eq F ▸ hC.2.2.1) (by
    rw [o5_of_eq F]; exact hoo) (by
    have := hD; unfold Minimality.Delta24 at this; rw [o5_of_eq F]; exact this) hF1 hN1
  rw [tie_n7_V025_eq]
  have hn := F.neg 7 1 (by decide)
  have hf := yf52_pos F
  have hk : 0 < -(Yf x 5 2) * F.f 7 (x 1) := by nlinarith
  exact mul_pos hk hp

theorem a586_not_double (F : S0xFac 9 s0x_S24 x) (hC : T24.CbarIn x) (hp : 0 < Yf x 3 0)
    (hD : 0 < Den025 x) : ¬ (h025 x 3 = 1 ∧ h025 x 6 = 1) := by
  rintro ⟨h3, h6⟩
  have hDn : Den025 x ≠ 0 := hD.ne'
  have hh : ∀ i, h025 x i = 1 → ⟪x i - x 5, V025 x⟫ = Den025 x := by
    intro i hi; unfold h025 at hi; field_simp at hi; exact hi
  have h2 := h025_502 F hDn
  have e2 := hh 2 h2.2.2
  have e3 := hh 3 h3
  have e6 := hh 6 h6
  have sub : ∀ i j : Fin 7, ⟪x i - x j, V025 x⟫ = ⟪x i - x 1, V025 x⟫ - ⟪x j - x 1, V025 x⟫ := by
    intro i j; rw [← inner_sub_left]; congr 1; abel
  have hden : Den025 x = ⟪x 0 - x 1, V025 x⟫ - ⟪x 5 - x 1, V025 x⟫ := by rw [Den025, sub]
  rw [sub] at e2 e3 e6
  have i3 := a586_inner_Yf F 3
  have i5 := a586_inner_Yf F 5
  set a := ⟪x 0 - x 1, V025 x⟫
  set b2 := ⟪x 2 - x 1, V025 x⟫
  set g := ⟪x 6 - x 1, V025 x⟫
  have hq : 1 < Yf x 3 1 + Yf x 3 2 := by
    have h := hC.1; rw [omega3_yf F] at h
    have := (div_pos_iff_of_pos_right hp).mp h; linarith
  have hb2 : b2 = a := by linarith
  have hg : g = a := by linarith
  have h3a : (Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1) * a = 0 := by
    rw [hb2, hg] at i3
    have hP3 : ⟪x 3 - x 1, V025 x⟫ = a := by linarith
    linear_combination hP3 - i3
  have ha : a = 0 := by
    have hpos : 0 < Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1 := by linarith
    exact (mul_eq_zero.mp h3a).resolve_left hpos.ne'
  have h5 : ⟪x 5 - x 1, V025 x⟫ = 0 := by
    rw [i5, hb2, hg, ha]; ring
  rw [hden, h5, ha] at hD
  linarith

theorem frame_sub (F : S0xFac 9 s0x_S24 x) (i : Fin 7) :
    x i - x 1 = Yf x i 0 • (x 0 - x 1) + Yf x i 1 • (x 2 - x 1) + Yf x i 2 • (x 6 - x 1) := by
  have hE := frameE_det_ne_of_fac F
  have h3 := Minimality.Frame.frame_eq x 1 0 2 6 hE i
  rw [sub_eq_iff_eq_add']; simpa [Yf, Minimality.TailR0Cells.emb_frameE_eq] using h3

theorem geo4 (F : S0xFac 9 s0x_S24 x) :
    ⟪x 6 - x 4, x 0 - x 2⟫ = Yf x 4 1 * A025 x - Yf x 4 0 * B025 x + (Yf x 4 2 - 1) * delta012 x := by
  have h4 := frame_sub F 4
  have h6 : x 6 - x 4 = (-Yf x 4 0) • (x 0 - x 1) + (-Yf x 4 1) • (x 2 - x 1) +
      (1 - Yf x 4 2) • (x 6 - x 1) := by
    have : x 6 - x 4 = (x 6 - x 1) - (x 4 - x 1) := by abel
    rw [this, h4]; module
  have h02 : x 0 - x 2 = (1 : ℝ) • (x 0 - x 1) + (-1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by
    module
  rw [h6, h02, gram_comb]; unfold A025 B025 delta012; ring

theorem alpha_eq (x : Fin 7 → ℝ³) :
    ⟪x 0 - x 1, V025 x⟫ =
      (-(Yf x 5 2 * (A025 x * o5_of x + delta012 x))) * Gm x 0 0 +
        (-(Yf x 5 2 * (B025 x * o5_of x - delta012 x))) * Gm x 0 1 +
        (-(Yf x 5 2 * (A025 x + B025 x))) * Gm x 0 2 := by
  have h0 : x 0 - x 1 = (1 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by
    module
  conv_lhs => rw [h0, V025_eq, gram_comb]
  ring

theorem gamma_eq (x : Fin 7 → ℝ³) :
    ⟪x 6 - x 1, V025 x⟫ =
      (-(Yf x 5 2 * (A025 x * o5_of x + delta012 x))) * Gm x 0 2 +
        (-(Yf x 5 2 * (B025 x * o5_of x - delta012 x))) * Gm x 1 2 +
        (-(Yf x 5 2 * (A025 x + B025 x))) * Gm x 2 2 := by
  have h0 : x 6 - x 1 = (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (1 : ℝ) • (x 6 - x 1) := by
    module
  conv_lhs => rw [h0, V025_eq, gram_comb]
  ring

/-- **(4)**  The `h4 = h6` tie-break, on `α < 0`, `c > 1`, `B + δ > 0`. -/
theorem a586_tie46 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : T24.CbarIn x) (hb : 0 < Yf x 4 1)
    (ha : 0 < Yf x 4 0) (hc : 1 < Yf x 4 2) (hn4 : ⟪F.N 4, V025 x⟫ < 0) (hD : 0 < Den025 x)
    (hBd : 0 < B025 x + delta012 x) (hα : ⟪x 0 - x 1, V025 x⟫ < 0)
    (h46 : h025 x 4 = h025 x 6) : ⟪x 4, x 0 - x 2⟫ < ⟪x 6, x 0 - x 2⟫ := by
  have hv := v012_pos_of_ob1 F hO
  have hf := yf52_pos F
  have hAB : 0 < (Gm x 1 1 - Gm x 0 1) + (Gm x 0 0 - Gm x 0 1) := by
    have := hv.1; have := hv.2.1; unfold A025 B025 at *; linarith
  have hD01 : 0 < Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 := by have := hv.2.2.1; linarith
  have hpd : ⟪x 6 - x 1, V025 x⟫ < o5_of x * (-⟪x 0 - x 1, V025 x⟫) := by
    rw [alpha_eq x, gamma_eq x]
    have := pd_gamma (o5 := o5_of x) hD01 hf (gm_det_pos' F) hAB
    unfold A025 B025 delta012
    exact this
  have hDn : Den025 x ≠ 0 := hD.ne'
  have h2 := (h025_502 F hDn).2.2
  have sub : ∀ i j : Fin 7, ⟪x i - x j, V025 x⟫ = ⟪x i - x 1, V025 x⟫ - ⟪x j - x 1, V025 x⟫ := by
    intro i j; rw [← inner_sub_left]; congr 1; abel
  have hh : ∀ i, ⟪x i - x 5, V025 x⟫ = Den025 x * h025 x i := fun i => by
    unfold h025; field_simp
  have hden : Den025 x = ⟪x 0 - x 1, V025 x⟫ - ⟪x 5 - x 1, V025 x⟫ := by rw [Den025, sub]
  have e2 := hh 2; rw [h2, mul_one, sub] at e2
  have e46 : ⟪x 4 - x 5, V025 x⟫ = ⟪x 6 - x 5, V025 x⟫ := by rw [hh 4, hh 6, h46]
  rw [sub 4 5, sub 6 5] at e46
  have i4 := a586_inner_Yf F 4
  set a := ⟪x 0 - x 1, V025 x⟫
  set b2 := ⟪x 2 - x 1, V025 x⟫
  set g := ⟪x 6 - x 1, V025 x⟫
  have hb2 : b2 = a := by linarith
  have htie : (Yf x 4 0 + Yf x 4 1) * a + (Yf x 4 2 - 1) * g = 0 := by
    rw [hb2] at i4
    linear_combination i4.symm + e46
  have ho4b : omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := by
    rw [omega4_yf F]; field_simp
  have hp := p4 (o4 := omega4 x) (o5 := o5_of x) (A := A025 x) (B := B025 x) (dl := delta012 x) ha hb hc
    (by rw [o5_of_eq F]; exact hC.2.2.1) hα hpd htie ho4b (a586_f1_pos F hb hn4) hBd
  rw [← geo4 F] at hp
  rw [inner_sub_left] at hp
  linarith

/-! ### Assembly -/

/-- What remains of `OpenA583`: (2) `h4 ≤ h6` and (3) Fact 3 under the `N6`/`N8` guard, and the shape of the
`h4 = h6` tie (`α < 0`, `c > 1`, `B + δ > 0`; SAMPLED). -/
def OpenA583Rest (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  (0 ≤ ⟪F.N 6, V025 x⟫ ∨ 0 ≤ ⟪F.N 8, V025 x⟫ →
    h025 x 4 ≤ h025 x 6 ∧ (h025 x 3 < h025 x 4 ∨ h025 x 3 < 0)) ∧
  (0 ≤ ⟪F.N 8, V025 x⟫ → h025 x 4 = h025 x 6 →
    ⟪x 0 - x 1, V025 x⟫ < 0 ∧ 1 < Yf x 4 2 ∧ 0 < B025 x + delta012 x)

theorem openA583_of {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ha : Yf x 4 0 ≤ 1) (hd : Yf x 5 0 ≤ 1) (hR : HoleRows x) (hG : RegionA583 x)
    (hRest : OpenA583Rest x F)
    (h2 : ⟪F.N 2, V126 x⟫ ≤ 0) (hn3 : ⟪F.N 3, V126 x⟫ < 0) (hn4 : 0 < ⟪F.N 4, V126 x⟫) :
    OpenA583 x F := by
  have hC := Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR
  have H : Facts (Yf x) s t := facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  obtain ⟨hN0, hN2, hDen⟩ := v025_fixed_02 F hCR.1 H
  obtain ⟨-, -, hN1, hN5, -⟩ := A8.leafAnte_left hCR h2
  obtain ⟨hq, hr, hdf, hM1⟩ := hG
  have hN4 := n4_v025_neg F hCR.1 hC hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1 ha hd hq
    (by linarith) hdf hR hn3 hn4 hM1
  refine ⟨a586_n3_neg F hCR.1 hd hN5, a586_n7_pos F hC H.p41 hN4 hN1, hRest.1, ?_,
    a586_not_double F hC H.p30 hDen⟩
  intro h8
  obtain ⟨hle, -⟩ := hRest.1 (Or.inr h8)
  rcases hle.lt_or_eq with hlt | heq
  · exact Or.inl hlt
  · obtain ⟨hα, hc, hBd⟩ := hRest.2 h8 heq
    exact Or.inr ⟨heq, a586_tie46 F hCR.1 hC H.p41 H.p40 hc hN4 hDen hBd hα heq⟩

theorem v025_kill' {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ha : Yf x 4 0 ≤ 1) (hd : Yf x 5 0 ≤ 1) (hR : HoleRows x) (hG : RegionA583 x)
    (hRest : OpenA583Rest x F)
    (h2 : ⟪F.N 2, V126 x⟫ ≤ 0) (hn3 : ⟪F.N 3, V126 x⟫ < 0) (hn4 : 0 < ⟪F.N 4, V126 x⟫) : False :=
  v025_kill hCR ha hd hR hG (openA583_of hCR ha hd hR hG hRest h2 hn3 hn4) h2 hn3 hn4

theorem r13_false' {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ha : Yf x 4 0 ≤ 1) (hd : Yf x 5 0 ≤ 1) (hR : HoleRows x) (hG : RegionA583 x)
    (hRest : OpenA583Rest x F)
    (hR13 : R13 ⟪F.N 2, V126 x⟫ ⟪F.N 3, V126 x⟫ ⟪F.N 4, V126 x⟫ ⟪F.N 6, V126 x⟫ ⟪F.N 8, V126 x⟫
      (h126 x 5)) : False :=
  v025_kill' hCR ha hd hR hG hRest hR13.1.le hR13.2.1 hR13.2.2.1

end Minimality.A586
