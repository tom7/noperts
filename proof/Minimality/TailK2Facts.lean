module

public import Minimality.TailRowsC
public import Minimality.TailLamPos

@[expose] public section

namespace Minimality.TailK2Facts

open Matrix Minimality.T24.ResidueRows

/-! Frame level: the symmetric bilinear form of `G = (g00 g01 g02; g01 g11 g12; g02 g12 g22)`. -/

def bil (g00 g11 g22 g01 g02 g12 : ℝ) (u0 u1 u2 v0 v1 v2 : ℝ) : ℝ :=
  g00 * u0 * v0 + g11 * u1 * v1 + g22 * u2 * v2 + g01 * (u0 * v1 + u1 * v0) +
    g02 * (u0 * v2 + u2 * v0) + g12 * (u1 * v2 + u2 * v1)

theorem bil_comm (g00 g11 g22 g01 g02 g12 u0 u1 u2 v0 v1 v2 : ℝ) :
    bil g00 g11 g22 g01 g02 g12 u0 u1 u2 v0 v1 v2 =
      bil g00 g11 g22 g01 g02 g12 v0 v1 v2 u0 u1 u2 := by
  unfold bil; ring

/-- (F1) `z3 - z2 = <x3 - x2, u>_G > 0`, `u = (1,0,-1)`; rows `R1 = <u, (p,0,W)>`,
`R5A01 = <E0, x3 - x6>`, `OB02`, `OB12` and `|(p,0,W)|_G^2 > 0` (PD).  Strictness comes from the
rank-one term `Lam/(P W) |(p,0,W)|_G^2` (`Lam = (q-1)(1-r)/q > 0`). -/
theorem tailK2_f1 (p q r g00 g11 g22 g01 g02 g12 : ℝ)
    (hp : 0 < p) (hr0 : 0 < r) (hW : 0 < q + r - 1) (hq : 1 < q) (hr : r < 1)
    (hR1 : 0 ≤ bil g00 g11 g22 g01 g02 g12 1 0 (-1) p 0 (q + r - 1))
    (hR5 : 0 ≤ bil g00 g11 g22 g01 g02 g12 1 0 0 p q (r - 1))
    (h02 : g02 ≤ 0) (h12 : g12 ≤ 0)
    (hpd : 0 < bil g00 g11 g22 g01 g02 g12 p 0 (q + r - 1) p 0 (q + r - 1)) :
    0 < bil g00 g11 g22 g01 g02 g12 p (q - 1) r 1 0 (-1) := by
  have hq0 : 0 < q := by linarith
  have hP : 0 < p + (q + r - 1) := by linarith
  have hid : bil g00 g11 g22 g01 g02 g12 p (q - 1) r 1 0 (-1) =
      (r / (q + r - 1) + (q - 1) * (1 - r) / (q * (p + (q + r - 1)))) *
        bil g00 g11 g22 g01 g02 g12 1 0 (-1) p 0 (q + r - 1) +
      ((q - 1) / q) * bil g00 g11 g22 g01 g02 g12 1 0 0 p q (r - 1) +
      (q - 1) * (p / (q + r - 1)) * (-g02) + (q - 1) * (-g12) +
      ((q - 1) * (1 - r) / q) / ((p + (q + r - 1)) * (q + r - 1)) *
        bil g00 g11 g22 g01 g02 g12 p 0 (q + r - 1) p 0 (q + r - 1) := by
    unfold bil
    field_simp
    ring
  rw [hid]
  have h1 : 0 ≤ r / (q + r - 1) + (q - 1) * (1 - r) / (q * (p + (q + r - 1))) := by
    have : 0 ≤ (q - 1) * (1 - r) / (q * (p + (q + r - 1))) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos hq0 hP).le
    have : 0 ≤ r / (q + r - 1) := div_nonneg hr0.le hW.le
    linarith
  have h2 : 0 ≤ ((q - 1) / q) * bil g00 g11 g22 g01 g02 g12 1 0 0 p q (r - 1) :=
    mul_nonneg (div_nonneg (by linarith) hq0.le) hR5
  have h3 : 0 ≤ (q - 1) * (p / (q + r - 1)) * (-g02) :=
    mul_nonneg (mul_nonneg (by linarith) (div_nonneg hp.le hW.le)) (by linarith)
  have h4 : 0 ≤ (q - 1) * (-g12) := mul_nonneg (by linarith) (by linarith)
  have h5 : 0 < ((q - 1) * (1 - r) / q) / ((p + (q + r - 1)) * (q + r - 1)) *
        bil g00 g11 g22 g01 g02 g12 p 0 (q + r - 1) p 0 (q + r - 1) :=
    mul_pos (div_pos (div_pos (mul_pos (by linarith) (by linarith)) hq0) (mul_pos hP hW)) hpd
  nlinarith [mul_nonneg h1 hR1]

/-- (F2) `z4 - z3 = <x4 - x3, u>_G > 0` from rows `R4Q = <u, rho4>`, `T12346 = <u, r12>`,
`g < 0`, `d4 > 0`, `p < a`, `a + c > 1`, `b > 0`, and `|u|_G^2 > 0`.
`x4 - x3 = y1 rho4 + y2 r12 + c0 u`; strictness from `c0 |u|_G^2` (`c0 > 0` iff `a > p`). -/
theorem tailK2_f2 (p q r a b c g00 g11 g22 g01 g02 g12 : ℝ)
    (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) (hW : 0 < q + r - 1) (hk : 0 < a + c - 1)
    (hpa : p < a)
    (hg : b * (p + r) - (a + c - 1) * (q - 1) < 0)
    (hd4 : 0 < a * (q + r - 1) - p * (b + c - 1))
    (hR4 : 0 ≤ bil g00 g11 g22 g01 g02 g12 1 0 (-1)
      (p * (a + b + c - 1)) (b * (p + (q + r - 1))) ((q + r - 1) * (a + c - 1) - p * b))
    (hT : 0 ≤ bil g00 g11 g22 g01 g02 g12 1 0 (-1)
      0 (a - p - (a * q - b * p)) (c * p - a * r))
    (hu : 0 < bil g00 g11 g22 g01 g02 g12 1 0 (-1) 1 0 (-1)) :
    0 < bil g00 g11 g22 g01 g02 g12 (a - p) (b - q) (c - r) 1 0 (-1) := by
  set g := b * (p + r) - (a + c - 1) * (q - 1) with hgdef
  have hsg : 0 < a + b + c - 1 := by linarith
  have hP : 0 < p + (q + r - 1) := by linarith
  have hDel : 0 < p * (a + b + c - 1) - a * g := by
    have := mul_pos hp hsg; have := mul_pos ha (neg_pos.mpr hg); nlinarith
  have hid : bil g00 g11 g22 g01 g02 g12 (a - p) (b - q) (c - r) 1 0 (-1) =
      ((a - p) * ((p + (q + r - 1)) - g) / ((p + (q + r - 1)) * (p * (a + b + c - 1) - a * g))) *
        bil g00 g11 g22 g01 g02 g12 1 0 (-1)
          (p * (a + b + c - 1)) (b * (p + (q + r - 1))) ((q + r - 1) * (a + c - 1) - p * b) +
      (((a + b + c - 1) - g) / (p * (a + b + c - 1) - a * g)) *
        bil g00 g11 g22 g01 g02 g12 1 0 (-1) 0 (a - p - (a * q - b * p)) (c * p - a * r) +
      ((a - p) * (-g) * (a * (q + r - 1) - p * (b + c - 1)) /
        ((p + (q + r - 1)) * (p * (a + b + c - 1) - a * g))) *
        bil g00 g11 g22 g01 g02 g12 1 0 (-1) 1 0 (-1) := by
    have hD : p * (a + b + c - 1) - a * g ≠ 0 := hDel.ne'
    have hP' : p + (q + r - 1) ≠ 0 := hP.ne'
    rw [hgdef] at hD ⊢
    unfold bil
    field_simp
    ring
  rw [hid]
  have y1 : 0 ≤ (a - p) * ((p + (q + r - 1)) - g) / ((p + (q + r - 1)) * (p * (a + b + c - 1) - a * g)) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos hP hDel).le
  have y2 : 0 ≤ ((a + b + c - 1) - g) / (p * (a + b + c - 1) - a * g) :=
    div_nonneg (by linarith) hDel.le
  have c0 : 0 < (a - p) * (-g) * (a * (q + r - 1) - p * (b + c - 1)) /
        ((p + (q + r - 1)) * (p * (a + b + c - 1) - a * g)) :=
    div_pos (mul_pos (mul_pos (by linarith) (by linarith)) hd4) (mul_pos hP hDel)
  nlinarith [mul_nonneg y1 hR4, mul_nonneg y2 hT, mul_pos c0 hu]

/-! x level: `Y` in frame coordinates (`Facts`), `G` any symmetric matrix (e.g. `Eᵀ E`, or
`frameGram x 1 0 2 6`), the rows exactly in the landed form `0 ≤ (G *ᵥ v) ⬝ᵥ w`. -/

theorem mulDot (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G) (u v : Fin 3 → ℝ) :
    (G *ᵥ u) ⬝ᵥ v = bil (G 0 0) (G 1 1) (G 2 2) (G 0 1) (G 0 2) (G 1 2)
      (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) := by
  have e10 : G 1 0 = G 0 1 := by simpa [transpose_apply] using congrFun (congrFun hGs 0) 1
  have e20 : G 2 0 = G 0 2 := by simpa [transpose_apply] using congrFun (congrFun hGs 0) 2
  have e21 : G 2 1 = G 1 2 := by simpa [transpose_apply] using congrFun (congrFun hGs 1) 2
  simp only [mulVec, dotProduct, Fin.sum_univ_three, bil, e10, e20, e21]
  ring

theorem tailK2_f1_x {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G)
    (hW : 0 < Y 3 1 + Y 3 2 - 1) (hq1 : 1 < Y 3 1) (hr1 : Y 3 2 < 1)
    (hOB02 : G 0 2 ≤ 0) (hOB12 : G 1 2 ≤ 0)
    (hR1 : 0 ≤ (G *ᵥ (Y 0 - Y 6)) ⬝ᵥ ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1])
    (hR5 : 0 ≤ (G *ᵥ (Y 0 - Y 1)) ⬝ᵥ (Y 3 - Y 6))
    (hpd : 0 < (G *ᵥ ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]) ⬝ᵥ ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]) :
    (G *ᵥ (Y 0 - Y 6)) ⬝ᵥ Y 2 < (G *ᵥ (Y 0 - Y 6)) ⬝ᵥ Y 3 := by
  simp only [mulDot G hGs] at hR1 hR5 hpd ⊢
  simp only [Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6] at hR1 hR5 ⊢
  have := tailK2_f1 (Y 3 0) (Y 3 1) (Y 3 2) (G 0 0) (G 1 1) (G 2 2) (G 0 1) (G 0 2) (G 1 2)
    H.p30 H.p32 hW hq1 hr1 (by simpa using hR1) (by simpa using hR5) hOB02 hOB12 (by simpa using hpd)
  simp at *
  unfold bil at *
  nlinarith [this]

theorem tailK2_f2_x {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G)
    (hW : 0 < Y 3 1 + Y 3 2 - 1)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0)
    (hA4 : 0 < Y 4 0 + Y 4 2 - 1)
    (hpa : Y 3 0 < Y 4 0)
    (hR4 : 0 ≤ (G *ᵥ (Y 0 - Y 6)) ⬝ᵥ
      ![Y 3 0 * (Y 4 0 + Y 4 1 + Y 4 2 - 1),
        Y 4 1 * (Y 3 0 + (Y 3 1 + Y 3 2 - 1)),
        (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 3 0 * Y 4 1])
    (hT : 0 ≤ (G *ᵥ ![0, Y 4 0 - Y 3 0 - (Y 4 0 * Y 3 1 - Y 4 1 * Y 3 0),
        Y 4 2 * Y 3 0 - Y 4 0 * Y 3 2]) ⬝ᵥ (Y 0 - Y 6))
    (hu : 0 < (G *ᵥ (Y 0 - Y 6)) ⬝ᵥ (Y 0 - Y 6)) :
    (G *ᵥ (Y 0 - Y 6)) ⬝ᵥ Y 3 < (G *ᵥ (Y 0 - Y 6)) ⬝ᵥ Y 4 := by
  have hg' : Y 4 1 * (Y 3 0 + Y 3 2) - (Y 4 0 + Y 4 2 - 1) * (Y 3 1 - 1) < 0 := by
    have e : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det =
        Y 4 1 * (Y 3 0 + Y 3 2) - (Y 4 0 + Y 4 2 - 1) * (Y 3 1 - 1) := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]
      simp; ring
    linarith
  have hd4 : 0 < Y 4 0 * (Y 3 1 + Y 3 2 - 1) - Y 3 0 * (Y 4 1 + Y 4 2 - 1) := by
    have e : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det =
        Y 4 0 * (Y 3 1 + Y 3 2 - 1) - Y 3 0 * (Y 4 1 + Y 4 2 - 1) := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY2, H.hY6]
      simp; ring
    have := H.d4
    linarith
  simp only [mulDot G hGs] at hR4 hT hu ⊢
  simp only [Pi.sub_apply, H.hY0, H.hY6] at hR4 hT hu ⊢
  rw [bil_comm] at hT
  have := tailK2_f2 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (G 0 0) (G 1 1) (G 2 2)
    (G 0 1) (G 0 2) (G 1 2) H.p30 H.p40 H.p41 hW hA4 hpa hg' hd4
    (by simpa using hR4) (by simpa using hT) (by simpa using hu)
  simp at *
  unfold bil at *
  nlinarith [this]

/-! Satisfiability: tail point `YT1` (`Facts`, `g < 0`, `p < a`, `q > 1`, `r < 1`, ...) and an exact
symmetric positive definite `G` with `G 0 1, G 0 2, G 1 2 <= 0` satisfying all four rows. -/

noncomputable def Gex : Matrix (Fin 3) (Fin 3) ℝ := !![4, -3/5, -1/10; -3/5, 4, -3/10; -1/10, -3/10, 9/10]

theorem Gex_symm : Gexᵀ = Gex := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Gex]

theorem tailK2_f1_ex :
    (Gex *ᵥ (TailRowsC.YT1 0 - TailRowsC.YT1 6)) ⬝ᵥ TailRowsC.YT1 2 <
      (Gex *ᵥ (TailRowsC.YT1 0 - TailRowsC.YT1 6)) ⬝ᵥ TailRowsC.YT1 3 := by
  refine tailK2_f1_x TailRowsC.facts_T1 Gex Gex_symm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  simp [Gex, TailRowsC.YT1, Matrix.vecHead, Matrix.vecTail] <;> norm_num

theorem tailK2_f2_ex :
    (Gex *ᵥ (TailRowsC.YT1 0 - TailRowsC.YT1 6)) ⬝ᵥ TailRowsC.YT1 3 <
      (Gex *ᵥ (TailRowsC.YT1 0 - TailRowsC.YT1 6)) ⬝ᵥ TailRowsC.YT1 4 := by
  refine tailK2_f2_x TailRowsC.facts_T1 Gex Gex_symm ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  simp [Gex, TailRowsC.YT1, Matrix.det_fin_three, Matrix.vecHead, Matrix.vecTail] <;> norm_num

end Minimality.TailK2Facts
