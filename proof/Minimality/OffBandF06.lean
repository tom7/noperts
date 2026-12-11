/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.HeadRowsC0234
public import Minimality.HeadRowsB
public import Minimality.TailLamPos

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Minimality.OffBandF06

open scoped Matrix
open Minimality Minimality.RimCell Minimality.T24.ResidueRows
  Minimality.HeadRowsC0234 Minimality.HeadRowsB Minimality.TailLamPos

/-- Off-band `b3 := -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 0]).det`, positive by `H.b3`. -/
def b3Val (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 0]).det

/-- `hAW := (a + c - 1) * W - b * p` with `W = q + r - 1`. -/
def hAWVal (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) - Y 4 1 * Y 3 0

/-- **(1) `hAW_eq`**: `hAW = b3 + (r - 1) * (a + b + c - 1)`. -/
theorem hAW_eq {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    hAWVal Y = b3Val Y + (Y 3 2 - 1) * (Y 4 0 + Y 4 1 + Y 4 2 - 1) := by
  simp only [hAWVal, b3Val, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.sub_apply, H.hY0, H.hY6]
  ring

private theorem gram_symm (E : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    (Eᵀ * E) i j = (Eᵀ * E) j i := by
  have h := congrFun (congrFun (Matrix.transpose_mul Eᵀ E) i) j
  simpa [Matrix.transpose_apply] using h.symm

/-- **(2) Exact algebraic identity for `z0_le_z6_offBand`** in frame Gram coordinates
`G = Eᵀ * E`. -/
theorem offBandF06_identity {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (E : Matrix (Fin 3) (Fin 3) ℝ) :
    let p := Y 3 0
    let q := Y 3 1
    let r := Y 3 2
    let W := q + r - 1
    let G := Eᵀ * E
    let A := (G *ᵥ (Y 0 - Y 2)) ⬝ᵥ ![p, W, 0]
    let C := (G *ᵥ (Y 3 - Y 2)) ⬝ᵥ ![p, W, 0]
    let R4 := (G *ᵥ (Y 0 - Y 6)) ⬝ᵥ
      ![p * (Y 4 0 + Y 4 1 + Y 4 2 - 1),
        Y 4 1 * (p + W),
        W * (Y 4 0 + Y 4 2 - 1) - p * Y 4 1]
    let G02 := G 0 2
    let G12 := G 1 2
    (p + q - 1) * hAWVal Y * ((G *ᵥ (Y 6 - Y 0)) ⬝ᵥ (Y 6 - Y 3)) =
      (q - 1) * b3Val Y * A + b3Val Y * C + (r - 1) * (p + q - 1) * R4 -
        (p + q + r - 1) * b3Val Y * (p * G02 + W * G12) := by
  have h10 : (Eᵀ * E) 1 0 = (Eᵀ * E) 0 1 := gram_symm E 1 0
  have h20 : (Eᵀ * E) 2 0 = (Eᵀ * E) 0 2 := gram_symm E 2 0
  have h21 : (Eᵀ * E) 2 1 = (Eᵀ * E) 1 2 := gram_symm E 2 1
  simp only [hAWVal, b3Val, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.sub_apply, H.hY0, H.hY2, H.hY6, dotProduct, Matrix.mulVec,
    Fin.sum_univ_three, Fin.isValue]
  simp only [h10, h20, h21]
  ring

private theorem offBandF06_alg
    {p q r W b3 hAW A C R4 G02 G12 Z : ℝ}
    (hp : 0 < p) (hq : 1 < q) (hr : 1 < r) (hW : W = q + r - 1)
    (hb3 : 0 < b3) (hhAW : 0 < hAW)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hR4 : 0 ≤ R4) (hG02 : G02 ≤ 0) (hG12 : G12 ≤ 0)
    (hid : (p + q - 1) * hAW * Z =
      (q - 1) * b3 * A + b3 * C + (r - 1) * (p + q - 1) * R4 -
        (p + q + r - 1) * b3 * (p * G02 + W * G12)) :
    0 ≤ Z ∧ (Z = 0 → A = 0 ∧ C = 0 ∧ R4 = 0 ∧ G02 = 0 ∧ G12 = 0) := by
  have hWp : 0 < W := by linarith
  have hpq : 0 < p + q - 1 := by linarith
  have hpqr : 0 < p + q + r - 1 := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hGneg : p * G02 + W * G12 ≤ 0 := by nlinarith
  have ht1 : 0 ≤ (q - 1) * b3 * A := mul_nonneg (mul_pos hq1 hb3).le hA
  have ht2 : 0 ≤ b3 * C := mul_nonneg hb3.le hC
  have ht3 : 0 ≤ (r - 1) * (p + q - 1) * R4 := mul_nonneg (mul_pos hr1 hpq).le hR4
  have ht4 : 0 ≤ -(p + q + r - 1) * b3 * (p * G02 + W * G12) := by
    nlinarith [mul_pos hpqr hb3]
  have hprod : 0 ≤ (p + q - 1) * hAW * Z := by linarith
  have hZ : 0 ≤ Z := nonneg_of_mul_nonneg_right hprod (mul_pos hpq hhAW)
  refine ⟨hZ, ?_⟩
  intro hz
  rw [hz, mul_zero] at hid
  have e1 : (q - 1) * b3 * A = 0 := by linarith
  have e2 : b3 * C = 0 := by linarith
  have e3 : (r - 1) * (p + q - 1) * R4 = 0 := by linarith
  have e4 : -(p + q + r - 1) * b3 * (p * G02 + W * G12) = 0 := by linarith
  have hA0 : A = 0 := (mul_eq_zero.1 e1).resolve_left (mul_pos hq1 hb3).ne'
  have hC0 : C = 0 := (mul_eq_zero.1 e2).resolve_left hb3.ne'
  have hR40 : R4 = 0 := (mul_eq_zero.1 e3).resolve_left (mul_pos hr1 hpq).ne'
  have hGsum0 : p * G02 + W * G12 = 0 := by
    rcases mul_eq_zero.1 e4 with hmult | hsum
    · exfalso; nlinarith [mul_pos hpqr hb3]
    · exact hsum
  have hG02_0 : G02 = 0 := by nlinarith
  have hG12_0 : G12 = 0 := by nlinarith
  exact ⟨hA0, hC0, hR40, hG02_0, hG12_0⟩

/-- **(3) `z0_le_z6_offBand` and tie corollary**: under the union of the hypotheses of
`HeadRowsC0234.c0234a_of_not_rupert`, `HeadRowsB.c0234c_of_not_rupert`, and
`TailLamPos.r4_of_not_rupert_of_Q`, together with `1 < q`, `1 < r`, `OB1` (`G02 ≤ 0`, `G12 ≤ 0`),
and `¬ IsRupert`, we get `0 ≤ <x6 - x0, x6 - x3>_G`, and equality forces
`A = 0 ∧ C = 0 ∧ R4 = 0 ∧ G02 = 0 ∧ G12 = 0`. -/
theorem z0_le_z6_offBand {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq : 1 < Y 3 1) (hr : 1 < Y 3 2)
    (hAW : Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1))
    (hLam : 0 < (1 - Y 3 2) * dA2 Y + Y 3 2 * dA6 Y)
    (h31 : 0 < (Y 4 2 - Y 3 2) * Y 3 0 + Y 3 2 * dH4 Y)
    (h35 : 0 < (Y 4 2 - Y 3 2) * dH5 Y + dH4 Y * (Y 3 2 - Y 5 2))
    (h45 : Y 5 2 * (dH0 Y - dH4 Y) < Y 4 2 * (dH0 Y - dH5 Y))
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0)
    (hQ : 0 < (Y 4 0 + Y 4 1 + Y 4 2 - 1) -
      t * ((Y 4 0 - 1) * (Y 5 1 + Y 5 2) - (Y 5 0 - 1) * (Y 4 1 + Y 4 2)))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hG02 : (Eᵀ * E) 0 2 ≤ 0) (hG12 : (Eᵀ * E) 1 2 ≤ 0)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    let G := Eᵀ * E
    let W := Y 3 1 + Y 3 2 - 1
    let A := (G *ᵥ (Y 0 - Y 2)) ⬝ᵥ ![Y 3 0, W, 0]
    let C := (G *ᵥ (Y 3 - Y 2)) ⬝ᵥ ![Y 3 0, W, 0]
    let R4 := (G *ᵥ (Y 0 - Y 6)) ⬝ᵥ
      ![Y 3 0 * (Y 4 0 + Y 4 1 + Y 4 2 - 1),
        Y 4 1 * (Y 3 0 + W),
        W * (Y 4 0 + Y 4 2 - 1) - Y 3 0 * Y 4 1]
    0 ≤ (G *ᵥ (Y 6 - Y 0)) ⬝ᵥ (Y 6 - Y 3) ∧
    ((G *ᵥ (Y 6 - Y 0)) ⬝ᵥ (Y 6 - Y 3) = 0 →
      A = 0 ∧ C = 0 ∧ R4 = 0 ∧ G 0 2 = 0 ∧ G 1 2 = 0) := by
  have hW : 0 < Y 3 1 + Y 3 2 - 1 := by linarith
  have hA := c0234a_of_not_rupert H hW hr hAW hLam h31 h35 h45 E hE hnot
  have hC := c0234c_of_not_rupert H hW hr hAW hLam h31 h35 h45 E hE hnot
  have hR4 := r4_of_not_rupert_of_Q H hW hg hQ E hE hnot
  have hb3 : 0 < b3Val Y := neg_pos.mpr H.b3
  have hhAW : 0 < hAWVal Y := by simp only [hAWVal]; linarith
  exact offBandF06_alg H.p30 hq hr rfl hb3 hhAW hA hC hR4 hG02 hG12 (offBandF06_identity H E)

end Minimality.OffBandF06
